@echo off
setlocal
cd /d "%~dp0"
set "ELAN_HOME=%CD%\.elan"
set "PATH=%ELAN_HOME%\bin;%PATH%"
if /i "%~1"=="all" goto all
if /i "%~1"=="audit" goto audit
if /i "%~1"=="conwayguy" goto conwayguy
if /i "%~1"=="class718" goto class718
if /i "%~1"=="lower" goto lower
if /i "%~1"=="overlap" goto overlap
call lake build Lab || exit /b 1
call lake env lean Lab.lean || exit /b 1
python search.py
exit /b %errorlevel%

:all
python scripts\verify.py
exit /b %errorlevel%

:audit
call lake build || exit /b 1
call lake env lean Audit.lean
exit /b %errorlevel%

:conwayguy
call lake build Lab || exit /b 1
call lake env lean ConwayGuy.lean
exit /b %errorlevel%

:overlap
call lake build Lab || exit /b 1
call lake env lean Overlap.lean || exit /b 1
python overlap.py
exit /b %errorlevel%

:lower
call lake build Lab || exit /b 1
call lake env lean Lower.lean
exit /b %errorlevel%

:class718
call lake build Lower || exit /b 1
call lake env lean Class718.lean
exit /b %errorlevel%
