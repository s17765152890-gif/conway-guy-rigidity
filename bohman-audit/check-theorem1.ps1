$ErrorActionPreference = 'Stop'
Push-Location (Split-Path $PSScriptRoot -Parent)
try {
    $lake = 'lake'
    if (Test-Path '.elan/bin/lake.exe') {
        $env:ELAN_HOME = Join-Path $PWD '.elan'
        $lake = Join-Path $PWD '.elan/bin/lake.exe'
    }
    & $lake build ConwayGuy
    if ($LASTEXITCODE) { exit $LASTEXITCODE }
    $env:LEAN_PATH = $PSScriptRoot
    & $lake env lean --version
    if ($LASTEXITCODE) { exit $LASTEXITCODE }
    foreach ($module in 'SuffixBridge','TailBridge','Window','Claim2','Claim1','Claim3','Theorem1') {
        & $lake env lean -o "bohman-audit/$module.olean" "bohman-audit/$module.lean"
        if ($LASTEXITCODE) { exit $LASTEXITCODE }
    }
} finally {
    Pop-Location
}
