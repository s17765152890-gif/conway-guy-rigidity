# 718 七项重合：逐行内核证书

本轮完成五个核心。SevenProof.heavy_checked覆盖顶部七项核的 403 个 x，51 个文件，每个最多八行。Lean 的 heavy_trace 核验完整行表；每行的候选 y、预计算差集与允许位集均由内核检查。Rows.trace_all 将证书还原为既有的 allBits，check_rows 接回既有 check，不要求假设存在某个候选。Python 仅生成 Lean 源码。最重核 51 块各自峰值工作集 510–612 MiB，每块 7.22–38.24 秒；合并 317 MiB、2.18 秒。早期直接合并 12 个未经缓存的行时曾达 1253 MiB 并按预算停止。

扩展核心 239、238、261、283（编号按种子七项组合的字典序，从 0 开始）均通过。各有 62、100、119、117 行。连同最重核，本轮共 801 行。剩余准确目标为 forall k in SevenProof.outstanding, SevenProof.check k = true；outstanding_count 无公理并给出长度 155。forced_of_outstanding 的公理为 propext、Classical.choice、Quot.sound。

复核从 E:\\Lean-Math-Lab 使用 Windows PowerShell 运行。该目录已有本地工具链、依赖及上轮的 olean。

```powershell
$d=Join-Path $PWD 'research-718-scale/seven-proof'
$env:ELAN_HOME=Join-Path $PWD '.elan'
$env:LEAN_PATH=$d
foreach ($m in 'Rows','HeavyBase','CachedRow') {
  & .\.elan\bin\lake.exe env lean -o "$d/$m.olean" "$d/$m.lean"
  if ($LASTEXITCODE -ne 0) { throw $m }
}
& "$d/CheckRows.ps1" -First 0 -Last 50
& "$d/CheckSmall.ps1" -CoreIds @(239,238,261,283)
foreach ($m in 'HeavyResult','BatchResult') {
  & .\.elan\bin\lake.exe env lean -o "$d/$m.olean" "$d/$m.lean"
  if ($LASTEXITCODE -ne 0) { throw $m }
}
```

单块可用相同 First 和 Last 重跑。峰值和耗时在同名 .metrics 文件。下一块可从字典序编号对应核心 [433,510,581,590,592,593,594] 开始。
