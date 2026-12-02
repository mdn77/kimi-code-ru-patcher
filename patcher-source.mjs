import { createHash } from 'node:crypto';
import { copyFile, mkdir, mkdtemp, readFile, readdir, rm, unlink, writeFile } from 'node:fs/promises';
import { existsSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { basename, dirname, join, resolve, sep } from 'node:path';
import { Readable } from 'node:stream';
import { fileURLToPath } from 'node:url';
import * as asar from '@electron/asar';
import { parse } from '@babel/parser';

process.noAsar = true;

const packageDirectory = dirname(fileURLToPath(import.meta.url));
const dictionary = JSON.parse(await readFile(join(packageDirectory, 'dictionary.json'), 'utf8'));
const byProperty = new Map();
const directValues = new Map();
const ambiguous = new Set();
for (const entry of dictionary.entries) {
  if (entry.en === entry.ru) continue;
  byProperty.set(`${entry.key.split('.').at(-1)}\0${entry.en}`, entry.ru);
  if (entry.en.length < 12 && !entry.en.includes(' ')) continue;
  if (directValues.has(entry.en) && directValues.get(entry.en) !== entry.ru) ambiguous.add(entry.en);
  else directValues.set(entry.en, entry.ru);
}
for (const key of ambiguous) directValues.delete(key);

function quote(value) {
  return JSON.stringify(value).replaceAll('\u2028', '\\u2028').replaceAll('\u2029', '\\u2029');
}

const pluralRule = "function(choice,choicesLength){var value=Math.abs(choice),lastDigit=value%10,lastTwoDigits=value%100;if(choicesLength===2)return value===1?0:1;if(lastDigit===1&&lastTwoDigits!==11)return 1;if(lastDigit>=2&&lastDigit<=4&&(lastTwoDigits<12||lastTwoDigits>14))return 2;return 0}";

function propertyName(property) {
  if (property.key?.type === 'Identifier') return property.key.name;
  if (property.key?.type === 'StringLiteral') return property.key.value;
  return null;
}

function patchJavaScript(source) {
  const ast = parse(source, { sourceType: 'unambiguous', errorRecovery: false });
  const replacements = new Map();
  let pluralInjections = 0;
  const add = (start, end, text) => {
    if (!replacements.has(start)) replacements.set(start, { start, end, text });
  };
  function walk(value) {
    if (Array.isArray(value)) {
      for (const item of value) walk(item);
      return;
    }
    if (value === null || typeof value !== 'object') return;
    if (value.type === 'ObjectProperty' && value.value?.type === 'StringLiteral') {
      const key = propertyName(value);
      if (key !== null) {
        const translated = byProperty.get(`${key}\0${value.value.value}`);
        if (translated !== undefined) add(value.value.start, value.value.end, quote(translated));
      }
    }
    if (value.type === 'StringLiteral') {
      const translated = directValues.get(value.value);
      if (translated !== undefined) add(value.start, value.end, quote(translated));
    }
    if (value.type === 'CallExpression' && value.arguments?.[0]?.type === 'ObjectExpression') {
      const options = value.arguments[0];
      const fallback = options.properties.find((property) => property.type === 'ObjectProperty' && propertyName(property) === 'fallbackLocale');
      const messages = options.properties.some((property) => property.type === 'ObjectProperty' && propertyName(property) === 'messages');
      const pluralRules = options.properties.find((property) => property.type === 'ObjectProperty' && propertyName(property) === 'pluralRules');
      if (messages && fallback?.value?.type === 'StringLiteral' && fallback.value.value === 'en') {
        if (pluralRules === undefined) {
          add(options.end - 1, options.end - 1, `${options.properties.length > 0 ? ',' : ''}pluralRules:{en:${pluralRule}}`);
          pluralInjections += 1;
        } else if (pluralRules.value?.type === 'ObjectExpression') {
          const hasEnglish = pluralRules.value.properties.some((property) => property.type === 'ObjectProperty' && propertyName(property) === 'en');
          if (!hasEnglish) {
            add(pluralRules.value.end - 1, pluralRules.value.end - 1, `${pluralRules.value.properties.length > 0 ? ',' : ''}en:${pluralRule}`);
            pluralInjections += 1;
          }
        }
      }
    }
    for (const [key, child] of Object.entries(value)) {
      if (key === 'loc' || key === 'start' || key === 'end' || key === 'extra') continue;
      if (child && typeof child === 'object') walk(child);
    }
  }
  walk(ast);
  const edits = [...replacements.values()].sort((a, b) => b.start - a.start);
  let output = source;
  for (const edit of edits) output = output.slice(0, edit.start) + edit.text + output.slice(edit.end);
  return { output, replacements: edits.length, pluralInjections };
}

async function filesUnder(root) {
  const output = [];
  async function visit(directory) {
    for (const entry of await readdir(directory, { withFileTypes: true })) {
      const path = join(directory, entry.name);
      if (entry.isDirectory()) await visit(path);
      else if (entry.isFile() && /\.(?:cjs|mjs|js)$/.test(entry.name)) output.push(path);
    }
  }
  if (existsSync(root)) await visit(root);
  return output;
}

function sha256(value) {
  return createHash('sha256').update(value).digest('hex');
}

function argumentsMap() {
  const args = process.argv.slice(2);
  const pathIndex = args.indexOf('--path');
  return {
    mode: args.includes('--restore') ? 'restore' : args.includes('--check') ? 'check' : 'install',
    root: pathIndex >= 0 ? resolve(args[pathIndex + 1]) : join(process.env.LOCALAPPDATA || '', 'Programs', 'Kimi Code'),
  };
}

async function latestManifest(resources) {
  const path = join(resources, 'kimi-ru-patcher', 'manifest.json');
  return existsSync(path) ? JSON.parse(await readFile(path, 'utf8')) : null;
}

async function restore(resources) {
  const manifestPath = join(resources, 'kimi-ru-patcher', 'manifest.json');
  const manifest = JSON.parse(await readFile(manifestPath, 'utf8'));
  for (const file of manifest.files) {
    const backup = await readFile(file.backup);
    if (sha256(backup) !== file.sha256) throw new Error(`Backup hash mismatch: ${file.backup}`);
    await copyFile(file.backup, file.path);
  }
  await unlink(manifestPath);
  console.log(JSON.stringify({ ok: true, action: 'restore', version: manifest.version, restoredFiles: manifest.files.length }));
}

async function run() {
  const { mode, root } = argumentsMap();
  const resources = join(root, 'resources');
  const archive = join(resources, 'app.asar');
  if (!existsSync(archive)) throw new Error(`Kimi Code resources not found: ${resources}`);
  if (mode === 'restore') {
    await restore(resources);
    return;
  }
  const existing = await latestManifest(resources);
  if (existing !== null) {
    console.log(JSON.stringify({ ok: true, action: mode, alreadyInstalled: true, version: existing.version }));
    return;
  }
  const packageJson = JSON.parse((await asar.extractFile(archive, 'package.json')).toString('utf8'));
  const extracted = await mkdtemp(join(tmpdir(), 'kimi-ru-asar-'));
  try {
    const archiveEntries = [];
    const collectFiles = (node, prefix = '') => {
      for (const [name, info] of Object.entries(node.files ?? {})) {
        const path = prefix === '' ? name : `${prefix}/${name}`;
        if (info.files !== undefined) collectFiles(info, path);
        else if (info.link === undefined) archiveEntries.push({ path, info });
      }
    };
    collectFiles(asar.getRawHeader(archive).header);
    const archiveFiles = archiveEntries.map((entry) => entry.path);
    const archiveInfo = new Map(archiveEntries.map((entry) => [entry.path, entry.info]));
    const candidates = archiveFiles
      .filter((path) => path.startsWith('out/') && /\.(?:cjs|mjs|js)$/.test(path))
      .map((archivePath) => ({ path: `asar://${archivePath}`, kind: 'asar', archivePath }));
    for (const directory of ['desktop-dist', 'web-dist']) {
      for (const path of await filesUnder(join(resources, directory))) candidates.push({ path, kind: 'external', resourcesPath: path });
    }
    const changed = [];
    const warnings = [];
    let nativeRussian = false;
    for (const candidate of candidates) {
      const source = candidate.kind === 'asar'
        ? (await asar.extractFile(archive, candidate.archivePath.replaceAll('/', sep))).toString('utf8')
        : await readFile(candidate.path, 'utf8');
      if (source.includes('Новая сессия') && source.includes('Русский')) nativeRussian = true;
      try {
        const patched = patchJavaScript(source);
        if (patched.replacements > 0 || patched.pluralInjections > 0) changed.push({ ...candidate, source, ...patched });
      } catch (error) {
        warnings.push({ file: candidate.path, error: error.message });
      }
    }
    const replacements = changed.reduce((sum, file) => sum + file.replacements, 0);
    const pluralInjections = changed.reduce((sum, file) => sum + file.pluralInjections, 0);
    if (nativeRussian) {
      console.log(JSON.stringify({ ok: true, action: mode, alreadyLocalized: true, version: packageJson.version }));
      return;
    }
    if (mode === 'check') {
      console.log(JSON.stringify({ ok: true, action: 'check', version: packageJson.version, changedFiles: changed.length, replacements, pluralInjections, warnings: warnings.length, installRoot: root }));
      return;
    }
    if (replacements < 20) throw new Error(`Only ${replacements} known strings found; no files were changed`);
    const stateRoot = join(resources, 'kimi-ru-patcher');
    const backupRoot = join(stateRoot, 'backups', new Date().toISOString().replaceAll(/[:.]/g, '-'));
    await mkdir(backupRoot, { recursive: true });
    const manifest = { format: 1, version: packageJson.version, createdAt: new Date().toISOString(), files: [] };
    try {
      await copyFile(archive, join(backupRoot, 'app.asar'));
      manifest.files.push({ path: archive, backup: join(backupRoot, 'app.asar'), sha256: await readFile(join(backupRoot, 'app.asar')).then(sha256) });
      let externalIndex = 0;
      for (const file of changed.filter((candidate) => candidate.kind === 'external')) {
        const backup = join(backupRoot, `external-${externalIndex++}-${basename(file.path)}`);
        await copyFile(file.resourcesPath, backup);
        manifest.files.push({ path: file.resourcesPath, backup, sha256: await readFile(backup).then(sha256) });
        await writeFile(file.resourcesPath, file.output, 'utf8');
      }
      const changedArchive = new Map(changed.filter((candidate) => candidate.kind === 'asar').map((candidate) => [candidate.archivePath, candidate.output]));
      const packed = join(extracted, 'app.asar');
      const streams = [];
      for (const archivePath of archiveFiles) {
        const info = archiveInfo.get(archivePath);
        const unpackedPath = join(`${archive}.unpacked`, archivePath);
        let content;
        if (changedArchive.has(archivePath)) content = Buffer.from(changedArchive.get(archivePath), 'utf8');
        else if (info.unpacked === true) {
          try {
            content = await readFile(unpackedPath);
          } catch {
            content = Buffer.alloc(info.size);
          }
        } else content = await asar.extractFile(archive, archivePath.replaceAll('/', sep));
        streams.push({
          path: archivePath,
          type: 'file',
          stat: { size: content.length, mode: info.executable === true ? 0o755 : 0o644 },
          unpacked: info.unpacked === true,
          streamGenerator: () => Readable.from(content),
        });
      }
      await asar.createPackageFromStreams(packed, streams);
      await copyFile(packed, archive);
      await mkdir(stateRoot, { recursive: true });
      await writeFile(join(stateRoot, 'manifest.json'), JSON.stringify(manifest, null, 2));
    } catch (error) {
      for (const file of manifest.files) {
        if (existsSync(file.backup)) await copyFile(file.backup, file.path);
      }
      throw error;
    }
    console.log(JSON.stringify({ ok: true, action: 'install', version: packageJson.version, changedFiles: changed.length, replacements, pluralInjections, warnings: warnings.length, backupRoot }));
  } finally {
    await rm(extracted, { recursive: true, force: true });
  }
}

run().catch((error) => {
  console.error(JSON.stringify({ ok: false, error: error.message, stack: process.env.KIMI_RU_DEBUG === '1' ? error.stack : undefined }));
  process.exitCode = 1;
});
