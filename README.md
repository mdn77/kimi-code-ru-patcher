<div align="center">
  <h1>Kimi Code Russian Patcher</h1>
  <img src="launcher/kimi-ru-icon.png" alt="Kimi Russian Patcher icon" width="96">
  <p><strong>A safe, self-contained Russian localization tool for Kimi Code Desktop on Windows x64.</strong></p>
  <p>No Node.js. No Python. No administrator rights. Your original files can always be restored.</p>
  <p>
    <a href="README.ru.md">Русская версия</a> ·
    <a href="https://github.com/mdn77/kimi-code-ru-patcher/releases/tag/v1.2.0">Download v1.2.0</a> ·
    <a href="#verification">Verification</a>
  </p>
  <p>
    <a href="https://github.com/mdn77/kimi-code-ru-patcher/releases/latest"><img src="https://img.shields.io/github/v/release/mdn77/kimi-code-ru-patcher?label=release" alt="Latest release"></a>
    <img src="https://img.shields.io/badge/platform-Windows%20x64-blue" alt="Windows x64">
    <img src="https://img.shields.io/badge/dependencies-none%20for%20users-success" alt="No dependencies">
    <a href="LICENSE"><img src="https://img.shields.io/badge/license-MIT-green" alt="MIT license"></a>
  </p>
  <img src="docs/images/02-russian-settings.png" alt="Kimi Code with Russian settings" width="900">
  <p><em>Kimi Code Desktop with the Russian interface enabled.</em></p>
</div>

## Download and install

**[Download KimiCode-Russian-Patcher-1.2.0-win-x64.zip](https://github.com/mdn77/kimi-code-ru-patcher/releases/download/v1.2.0/KimiCode-Russian-Patcher-1.2.0-win-x64.zip)**

### Recommended: graphical launcher

1. Extract the ZIP into a separate folder.
2. Run `Kimi Russian Patcher.exe`.
3. Click **Install Russian**. If Kimi Code is open, the launcher offers to close it gracefully first.
4. A large success panel appears. Click **Open Kimi Code**.
5. In Settings → General → Language, Russian is now available.

No terminal and no "press any key" step. To return to English, use **Restore English** in the same window; this restores the exact original files.

### Command-line fallback

| Command file | Purpose | Changes files? |
|---|---|---|
| `check-ru.cmd` | Detects the installed version and counts known strings | No |
| `install-ru.cmd` | Creates backups and applies the Russian localization | Yes, safely |
| `restore-ru.cmd` | Restores every original file from the backup | Yes, rollback |

For a custom installation folder:

```bat
install-ru.cmd "D:\Programs\Kimi Code"
```

## What you get

- Graphical Windows launcher with custom icon and clear success confirmation.
- **3,563 dictionary entries** covering the renderer, native menus, dialogs, tray, jump list and screenshot tools.
- Russian plural forms, including the 11–14 exceptions.
- JavaScript patching through an **AST parser**, not blind text replacement.
- Version detection and a compatibility dry-run.
- SHA-256 backups, idempotent installation and complete rollback.
- No runtime dependencies: the patcher uses the Electron executable already shipped with Kimi Code.

Unknown or newly introduced strings remain unchanged instead of breaking the application. Chinese stays available. Russian uses the English language slot in this unofficial patcher so it can support different versions; **Restore English** returns the original files exactly.

The source localization proposed to Kimi Code adds Russian as a third locale instead, so English remains available there.

## Screenshots

| Before: English | After: Russian |
|---|---|
| <img src="docs/images/01-english-home.png" alt="English Kimi Code home" width="440"> | <img src="docs/images/02-russian-settings.png" alt="Russian Kimi Code settings" width="440"> |

<div align="center">
  <img src="docs/images/03-language-selector.png" alt="Russian in the language selector" width="800">
  <p><em>Russian available directly in the language selector.</em></p>
</div>

## Restore the original

Fully close Kimi Code and run `restore-ru.cmd`.

Backups and the operation manifest are stored at:

```text
%LOCALAPPDATA%\Programs\Kimi Code\resources\kimi-ru-patcher
```

Keep this folder if you want to restore the original files later. Official updates may replace patched files; run the compatibility check again after updating.

## Compatibility

| Item | Status |
|---|---|
| Tested version | Kimi Code Desktop **1.6.0** |
| Operating system | Windows x64, per-user installation |
| Other compatible versions | Use `check-ru.cmd` first |
| Unknown strings | Left unchanged |
| Version already containing Russian | Detected and left unchanged |
| Administrator rights | Not required for a standard per-user installation |

## Verification

The release was tested on an isolated copy of official Kimi Code Desktop 1.6.0, never on the running user installation.

| Check | Result |
|---|---|
| Dry-run | **3,428 replacements in 9 files**, zero JavaScript parsing errors |
| Archive integrity | All **4,272 packed files** read successfully after installation |
| UI smoke test | Russian renderer opened in Chrome with no JavaScript errors |
| Idempotence | A second installation does not duplicate changes |
| Rollback | All 9 files restored with matching SHA-256 hashes |
| Published artifact | Downloaded ZIP hash and dry-run verified again |

## Build from source

Users of the ready-made ZIP do not need these commands. To refresh the dictionary, provide a checkout of Kimi Code containing `en` and `ru` locales:

```sh
npm install
node generate-dictionary.mjs /path/to/kimi-code .
npx esbuild patcher-source.mjs --bundle --platform=node --format=esm --target=node24 --outfile=patcher.mjs
```

The project includes the complete patcher source, dictionary generator, dependency lockfile and third-party notices.

## Disclaimer

This is an independent community project and is **not affiliated with or endorsed by Moonshot AI**. Close Kimi Code before applying or restoring the patch and save your work first.

The localization has also been offered to the official project in [MoonshotAI/kimi-code issue #4607](https://github.com/MoonshotAI/kimi-code/issues/4607).
