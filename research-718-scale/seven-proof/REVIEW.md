# 七项重合的四插槽约化

Lean 4.19.0。以下模块逐个编译成功。最终的无条件命题尚未证明。

Coverage.decompose（命名空间 SevenProof）从任意枚举得到七项交集和三个严格递增的新项。Verifier.forced_of_checks 把原问题约化到逐核证书。每次加一项的禁区来自当前核心的全部子集和差，因此下一层也会检出有符号组合取零的碰撞。allBits 只有在所有已访问的位置通过且剩余位集清空时才成功；bits_sound 不要求信任取最低位的实现。

Rejected/Residual 检查 330 个核覆盖，169 个因 718 本身有碰撞而排除。Top 在核 {433,510,550,581,587,592,594} 上通过完整检查。Reduction.pending_count 内核证明剩余 160 个；forced_of_pending 依赖这些逐核布尔证书。整个顶部七项核一次 decide 的试验达到约 3.9 GB 工作集后停止；没有为该核生成证明。下一步将该核按新增最小项 x 分开，共享预先核验的差集字面值，分别证明各行再合并。

重跑命令（PowerShell）：

```powershell
$ErrorActionPreference='Stop'
Set-Location 'E:\Lean-Math-Lab'
$d=Join-Path $PWD 'research-718-scale\seven-proof'
$env:ELAN_HOME=Join-Path $PWD '.elan'
$env:LEAN_PATH=$d
foreach ($m in 'Coverage','Verifier','Rejected','Residual','Top','Reduction') {
  & .\.elan\bin\lake.exe env lean -o "$d/$m.olean" "$d/$m.lean"
  if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
```

pending_count 无公理。forced_of_pending 的 #print axioms 为 propext、Classical.choice、Quot.sound。
