param([int]$First=0,[int]$Count=1)
$ErrorActionPreference='Stop'
$d=$PSScriptRoot
Set-Location (Resolve-Path (Join-Path $d '../..'))
$blocks=@(
'42,43,44,45,46,47,48,49,50,51,52,53'
'54,55,56,57,58,59,60,61,62,63,64,65'
'66,67,68,69,70,71,72,73,74,75,76,77'
'78,79,80,81,82,83,84,85,86,88,89,91'
'168,170,171,172,173,174,175,176,177,178,179,180'
'181,182,183,184,185,186,187,188,189,190,191,192'
'193,194,195,196,197,198,199,200,201,202,203,204'
'205,206,207,208,209,210,211,212,213,214,215,216'
'217,218,219,220,221,222,223,224,225,226,227,228'
'229,230,231,232,233,234,235,236,237,238,239,240'
'241,242,243,244,245,246,247,248,249,250,251,252'
'253,254,255,256,257,258,259,260,261,262,263,264'
'265,266,267,268,269,270,271,272,273,274,275,276'
'277,278,279,280,281,282,283,284,286,287,288,289'
'290,291,292,293,294,295,296,297,298,299,300,301'
'302,303,304,305,306,307,308,309,310,311,312,313'
'314,315,316,317,318,319,320,321,322,323,324,325'
'326,327,328,329,330,331,332,333,334,335,336,337'
'338,339,340,341,342,343,344,345,346,347,348,349'
'350,351,352,353,354,355,356,357,358,359,360,361'
'362,363,364,365,366,367,368,369,370,371,372,373'
'374,375,376,377,378,379,380,381,382,383,384,385'
'386,387,388,389,390,391,392,393,394,395,396,397'
'398,399,400,401,402,403,404,405,406,407,408,409'
'410,411,412,413,414,415,416,417,418,419,420,421'
'422,490,492,496,498,499,501,502,503,504,505,506'
'507,508,509,511,512,513,514,515,516,517,518,519'
'520,521,522,523,524,525,526,527,528,529,530,531'
'532,533,534,535,536,537,538,539,540,541,542,543'
'544,545,546,547,548,627,629,630,632,633,634,635'
'636,637,638,639,640,641,642,643,644,645,646,647'
'648,649,650,651,652,653,654,655,656,657,658,659'
'660,661,662,663,664,665,666,667,668,669,670,671'
'672,673,674,675,676,678'
)
foreach ($i in $First..($First+$Count-1)) {
 $m="HeavyBlock$i"
 $theorems=foreach ($x in $blocks[$i].Split(',')) { "theorem row_$x : row heavy $x=true := by decide" }
 $source=@('import HeavyBase','namespace SevenProof','set_option maxRecDepth 10000','set_option exponentiation.threshold 4096')+$theorems+@('end SevenProof')
 [IO.File]::WriteAllLines("$d/$m.lean",$source)
$deps=Get-ChildItem .lake/packages -Directory | ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' }
$env:LEAN_PATH="$d;$PWD\.lake\build\lib\lean;"+($deps -join ';')
$exe=Join-Path $PWD '.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe'

$sw=[Diagnostics.Stopwatch]::StartNew()
$p=Start-Process -WindowStyle Hidden -FilePath $exe -ArgumentList @('-o',"$d/$m.olean","$d/$m.lean") -RedirectStandardOutput "$d/$m.stdout" -RedirectStandardError "$d/$m.stderr" -PassThru
$peak=0
while (!$p.HasExited) {
 $p.Refresh()
 $peak=[Math]::Max([long]$peak,[long]$p.PeakWorkingSet64)
 if ($peak -gt 1250MB -or $sw.Elapsed.TotalSeconds -gt 90) { $p.Kill(); break }
 Start-Sleep -Milliseconds 150
}
$p.WaitForExit()
$stats="$m exit=$($p.ExitCode) peak_MiB=$([Math]::Round($peak/1MB)) elapsed_s=$([Math]::Round($sw.Elapsed.TotalSeconds,2))"
$stats | Set-Content "$d/$m.metrics"
$stats
Get-Content "$d/$m.stdout","$d/$m.stderr"
if ($p.ExitCode -ne 0) { throw "$m failed" }
}
