@echo off
cd /d "%~dp0"
py -B "%~dp0script\editor.py"
if errorlevel 1 pause
