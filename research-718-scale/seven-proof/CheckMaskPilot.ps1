param([switch]$OldRepresentative)
$ErrorActionPreference='Stop'
$d=$PSScriptRoot
Set-Location (Resolve-Path (Join-Path $d '../..'))
$modules=if ($OldRepresentative) { @('Core311') } else { @('MaskPilot','Pilot239','Pilot311','PilotResult') }
foreach ($m in $modules) {
$deps=Get-ChildItem .lake/packages -Directory | ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' }
$env:LEAN_PATH="$d;$PWD\.lake\build\lib\lean;"+($deps -join ';')
$exe=Join-Path $PWD '.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe'

$sw=[Diagnostics.Stopwatch]::StartNew()
$p=Start-Process -WindowStyle Hidden -FilePath $exe -ArgumentList @('-o',"$d/$m.olean","$d/$m.lean") -RedirectStandardOutput "$d/$m.stdout" -RedirectStandardError "$d/$m.stderr" -PassThru
$peak=0
while (!$p.HasExited) {
 $p.Refresh()
 $peak=[Math]::Max([long]$peak,[long]$p.PeakWorkingSet64)
 if ($peak -gt 680MB -or $sw.Elapsed.TotalSeconds -gt 90) { $p.Kill(); break }
 Start-Sleep -Milliseconds 150
}
$p.WaitForExit()
$stats="$m exit=$($p.ExitCode) peak_MiB=$([Math]::Round($peak/1MB)) elapsed_s=$([Math]::Round($sw.Elapsed.TotalSeconds,2))"
$stats | Set-Content "$d/$m.metrics"
$stats
Get-Content "$d/$m.stdout","$d/$m.stderr"
if ($p.ExitCode -ne 0) { throw "$m did not complete" }
}
