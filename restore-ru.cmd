@echo off
setlocal
set "KIMI_ROOT=%LOCALAPPDATA%\Programs\Kimi Code"
if not "%~1"=="" set "KIMI_ROOT=%~1"
set "ELECTRON_RUN_AS_NODE=1"
"%KIMI_ROOT%\Kimi Code.exe" "%~dp0patcher.mjs" --restore --path "%KIMI_ROOT%"
pause
