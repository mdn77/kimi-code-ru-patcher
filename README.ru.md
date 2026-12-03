<div align="center">
  <h1>Kimi Code Russian Patcher</h1>
  <p><strong>Безопасный самодостаточный русификатор для Kimi Code Desktop на Windows x64.</strong></p>
  <p>Не нужны Node.js, Python или права администратора. Оригинальные файлы всегда можно восстановить.</p>
  <p>
    <a href="README.md">English version</a> ·
    <a href="https://github.com/mdn77/kimi-code-ru-patcher/releases/tag/v1.0.1">Скачать v1.0.1</a> ·
    <a href="#проверка-выпуска">Проверки</a>
  </p>
  <p>
    <a href="https://github.com/mdn77/kimi-code-ru-patcher/releases/latest"><img src="https://img.shields.io/github/v/release/mdn77/kimi-code-ru-patcher?label=release" alt="Последний релиз"></a>
    <img src="https://img.shields.io/badge/platform-Windows%20x64-blue" alt="Windows x64">
    <img src="https://img.shields.io/badge/dependencies-none%20for%20users-success" alt="Нет зависимостей">
    <a href="LICENSE"><img src="https://img.shields.io/badge/license-MIT-green" alt="Лицензия MIT"></a>
  </p>
  <img src="docs/images/02-russian-settings.png" alt="Настройки Kimi Code на русском языке" width="900">
  <p><em>Kimi Code Desktop с русским интерфейсом.</em></p>
</div>

## Скачать и установить

**[Скачать KimiCode-Russian-Patcher-1.0.1-win-x64.zip](https://github.com/mdn77/kimi-code-ru-patcher/releases/download/v1.0.1/KimiCode-Russian-Patcher-1.0.1-win-x64.zip)**

1. Полностью закройте Kimi Code, включая значок в трее.
2. Распакуйте ZIP в отдельную папку.
3. Запустите `check-ru.cmd` — совместимость будет проверена без изменения файлов.
4. Запустите `install-ru.cmd` и дождитесь `"ok":true`.
5. Запустите Kimi Code. Пункт `English` в меню языка теперь называется `Русский`.

Для нестандартного пути установки:

```bat
install-ru.cmd "D:\Programs\Kimi Code"
```

| Файл | Назначение | Меняет файлы? |
|---|---|---|
| `check-ru.cmd` | Определяет версию и число знакомых строк | Нет |
| `install-ru.cmd` | Создаёт резервную копию и устанавливает перевод | Да, с защитой |
| `restore-ru.cmd` | Возвращает все оригинальные файлы | Да, откат |

## Возможности

- **3 566 записей словаря**: renderer, нативные меню, диалоги, трей, список переходов и инструменты скриншотов.
- Русские формы множественного числа, включая исключения 11–14.
- Изменение JavaScript через **AST-разбор**, а не слепую замену текста.
- Определение версии и проверка совместимости без изменений.
- Резервные копии SHA-256, защита от повторной установки и полный откат.
- Нет зависимостей: используется Electron, уже установленный вместе с Kimi Code.

Неизвестные и новые строки остаются нетронутыми, а не ломают приложение. Китайский язык остаётся доступным. Русский использует английский слот до восстановления оригинальных файлов.

## Скриншоты

| До: английский | После: русский |
|---|---|
| <img src="docs/images/01-english-home.png" alt="Главный экран Kimi Code на английском" width="440"> | <img src="docs/images/02-russian-settings.png" alt="Настройки Kimi Code на русском" width="440"> |

<div align="center">
  <img src="docs/images/03-language-selector.png" alt="Русский язык в переключателе" width="800">
  <p><em>Русский язык доступен прямо в переключателе.</em></p>
</div>

## Восстановление оригинала

Полностью закройте Kimi Code и запустите `restore-ru.cmd`.

Резервные копии и журнал операций находятся здесь:

```text
%LOCALAPPDATA%\Programs\Kimi Code\resources\kimi-ru-patcher
```

Не удаляйте эту папку, если хотите вернуть оригинал. Официальное обновление может заменить изменённые файлы — после него снова выполните проверку совместимости.

## Совместимость

| Параметр | Состояние |
|---|---|
| Проверенная версия | Kimi Code Desktop **1.5.1** |
| Операционная система | Windows x64, установка для текущего пользователя |
| Другие совместимые версии | Сначала запустите `check-ru.cmd` |
| Неизвестные строки | Остаются без изменений |
| Версия, уже содержащая русский | Определяется и не изменяется |
| Права администратора | Не нужны для обычной установки пользователя |

## Проверка выпуска

Релиз проверен на отдельной копии официального Kimi Code Desktop 1.5.1, а не на запущенном приложении пользователя.

| Проверка | Результат |
|---|---|
| Dry-run | **3 134 замены в 8 файлах**, ноль ошибок разбора JavaScript |
| Целостность архива | Все **4 272 упакованных файла** успешно прочитаны |
| Проверка UI | Русский renderer открыт в Chrome без JavaScript-ошибок |
| Идемпотентность | Повторная установка не дублирует изменения |
| Откат | Все 8 файлов восстановлены с совпадающими SHA-256 |
| Опубликованный ZIP | Хэш и dry-run дополнительно проверены после скачивания |

## Сборка из исходников

Пользователям готового ZIP эти команды не нужны. Для обновления словаря потребуется checkout Kimi Code с локалями `en` и `ru`:

```sh
npm install
node generate-dictionary.mjs /path/to/kimi-code .
npx esbuild patcher-source.mjs --bundle --platform=node --format=esm --target=node24 --outfile=patcher.mjs
```

В репозитории есть полный исходный код русификатора, генератор словаря, lockfile и уведомления о сторонних лицензиях.

## Отказ от ответственности

Это независимый проект сообщества, **не связанный с Moonshot AI и не одобренный им**. Перед установкой или восстановлением полностью закройте Kimi Code и сохраните важную работу.

Перевод также предложен в официальный проект: [MoonshotAI/kimi-code issue #4607](https://github.com/MoonshotAI/kimi-code/issues/4607).
