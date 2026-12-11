$ErrorActionPreference = 'Stop'
$root = Split-Path $PSScriptRoot -Parent
Set-Location $root
$env:ELAN_HOME = Join-Path $root '.elan'
$lake = Join-Path $env:ELAN_HOME 'bin/lake.exe'
$lean = Join-Path $env:ELAN_HOME 'bin/lean.exe'
& $lake build Class718
if ($LASTEXITCODE) { exit $LASTEXITCODE }
$cache = Join-Path $PSScriptRoot 'build'
[IO.Directory]::CreateDirectory($cache) | Out-Null
$paths = & $lake env python -c "import os; print(os.environ['LEAN_PATH'])"
if ($LASTEXITCODE) { exit $LASTEXITCODE }
$env:LEAN_PATH = "$cache;$paths"
& $lean -o (Join-Path $cache 'Scale.olean') (Join-Path $PSScriptRoot 'Scale.lean')
if ($LASTEXITCODE) { exit $LASTEXITCODE }
& $lean (Join-Path $PSScriptRoot 'SixSlots.lean')
if ($LASTEXITCODE) { exit $LASTEXITCODE }
& $lean (Join-Path $PSScriptRoot 'Boundary.lean')
if ($LASTEXITCODE) { exit $LASTEXITCODE }
& $lean (Join-Path $PSScriptRoot 'EightRetained.lean')
if ($LASTEXITCODE) { exit $LASTEXITCODE }
& $lean (Join-Path $PSScriptRoot 'ResidueChamber.lean')
exit $LASTEXITCODE
