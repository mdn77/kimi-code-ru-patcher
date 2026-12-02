import { readFile, writeFile, mkdir } from 'node:fs/promises';
import { join } from 'node:path';

const [repo, output] = process.argv.slice(2);

async function importLiteral(literal) {
  const source = `export default (${literal.replaceAll(' as const', '')})`;
  return (await import(`data:text/javascript;base64,${Buffer.from(source).toString('base64')}`)).default;
}

async function loadNamespaces(locale) {
  const directory = join(repo, 'packages/app-i18n/src/locales', locale);
  const { readdir } = await import('node:fs/promises');
  const result = {};
  for (const name of await readdir(directory)) {
    if (!name.endsWith('.ts')) continue;
    result[name.slice(0, -3)] = await importLiteral((await readFile(join(directory, name), 'utf8')).replace(/^export default /, '').replace(/;?\s*$/, ''));
  }
  return result;
}

function flatten(tree, prefix = '', output = []) {
  for (const [key, value] of Object.entries(tree)) {
    const path = prefix === '' ? key : `${prefix}.${key}`;
    if (typeof value === 'string') output.push({ key: path, value });
    else if (value && typeof value === 'object') flatten(value, path, output);
  }
  return output;
}

function localeEntries(en, ru) {
  const russian = new Map(flatten(ru).map((item) => [item.key, item.value]));
  return flatten(en).filter((item) => typeof russian.get(item.key) === 'string').map((item) => ({
    key: item.key,
    en: item.value,
    ru: russian.get(item.key),
  }));
}

async function extractObject(path, startMarker, endMarker) {
  const source = await readFile(path, 'utf8');
  const markerAt = source.indexOf(startMarker);
  if (markerAt < 0) throw new Error(`Missing ${startMarker} in ${path}`);
  const assignment = source.indexOf('=', markerAt);
  const start = source.indexOf('{', assignment);
  const end = source.indexOf(endMarker, start);
  if (start < 0 || end < 0) throw new Error(`Cannot extract ${path}`);
  return importLiteral(source.slice(start, end).trim().replace(/;$/, ''));
}

const en = await loadNamespaces('en');
const ru = await loadNamespaces('ru');
const entries = localeEntries(en, ru);
const extras = [
  ['apps/desktop/src/main/shell/menu.ts', 'const MENU_STRINGS:', ';\n\nfunction helpLinks'],
  ['apps/desktop/src/main/shell/context-menu.ts', 'const CONTEXT_MENU_STRINGS:', ';\n\nlet contextMenuLocale'],
  ['apps/desktop/src/main/app/quit-confirm.ts', 'const QUIT_CONFIRM_STRINGS:', ';\n\nlet quitConfirmLocale'],
  ['apps/desktop/src/main/shell/jump-list.ts', 'const JUMP_LIST_STRINGS:', ';\n\nexport function buildJumpListCategories'],
  ['apps/desktop/src/renderer/screenshot/ScreenshotOverlay.vue', 'const STRINGS =', ' as const;\n\nconst TOOL_KEYS'],
  ['apps/desktop/src/renderer/screenshot/ScreenshotLoupe.vue', 'const STRINGS =', ' as const;\n\nconst canvasRef'],
  ['apps/desktop/src/renderer/components/dialogs/screenshot-guidance-copy.ts', 'export const screenshotGuidanceCopy =', ';\n'],
];
for (const [path, start, end] of extras) {
  const value = await extractObject(join(repo, path), start, end);
  entries.push(...localeEntries(value.en, value.ru));
}
entries.push({ key: 'language.label', en: 'English', ru: 'Русский' });
const unique = new Map();
for (const entry of entries) unique.set(`${entry.key}\0${entry.en}`, entry);
await mkdir(output, { recursive: true });
await writeFile(join(output, 'dictionary.json'), JSON.stringify({ format: 1, entries: [...unique.values()] }, null, 2));
console.log(`Dictionary entries: ${unique.size}`);
