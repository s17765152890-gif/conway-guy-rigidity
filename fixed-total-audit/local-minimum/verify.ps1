param([switch]$Full)
$ErrorActionPreference='Stop'
$root=Split-Path (Split-Path $PSScriptRoot -Parent) -Parent
Push-Location $root
try {
    $env:ELAN_HOME=Join-Path $root '.elan'
    $lake=Join-Path $root '.elan/bin/lake.exe'
    $lean=Join-Path $root '.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean.exe'
    $deps=Join-Path $root 'research-718-scale/seven-proof'
    $cache=Join-Path $PSScriptRoot 'replay'
    if ($Full) {
        New-Item -ItemType Directory -Force $cache | Out-Null
        $env:LEAN_PATH=$cache
        & $lake build Class718 ConwayGuy
        if ($LASTEXITCODE) { exit $LASTEXITCODE }
    } else {
        $cache=$PSScriptRoot
        $env:LEAN_PATH="$cache;$(Split-Path $cache -Parent);$deps"
    }
    $env:LEAN_PATH=(& $lake env python -c "import os; print(os.environ['LEAN_PATH'])")
    if ($LASTEXITCODE) { exit $LASTEXITCODE }
    & $lean --version
    function Build-Proof([string]$source) {
        $name=[IO.Path]::GetFileNameWithoutExtension($source)
        Write-Host "Checking $name"
        & $lean -j1 -o "$cache/$name.olean" $source
        if ($LASTEXITCODE) { throw "Failed: $name" }
    }
    if ($Full) {
        Build-Proof "$deps/Coverage.lean"
        Build-Proof "$PSScriptRoot/../FixedTotal.lean"
        Build-Proof "$PSScriptRoot/BoundCore.lean"
        for ($j=0; $j -lt 78; $j+=3) { Build-Proof "$PSScriptRoot/BoundRows$j.lean" }
        Build-Proof "$PSScriptRoot/BoundTable.lean"
    }
    Build-Proof "$PSScriptRoot/Minimum.lean"
    Build-Proof "$PSScriptRoot/Entry.lean"
    Build-Proof "$PSScriptRoot/Persistence.lean"
} finally { Pop-Location }
