# Henry Chan Jung 的 13 元局部极值与进入维数

2026-12-12，本机 Lean 4.19.0。构造、原始计算结果和进入维数定律归 Henry Chan Jung，见 [Two Changes to Conway–Guy Sets Below Shen’s Bound](https://doi.org/10.5281/zenodo.25101201) 第 1、2、4 节。所核对 PDF 的 MD5 为 5f94c8b0cbe5ba174da821263311cb06，与 Zenodo 元数据一致。[Shen 预印本 v1](https://arxiv.org/abs/2612.17291v1) 的相关问题是 §5(1)。此前独立计算核对记录来自项目交接。本目录提供 Lean 形式化和重放入口。

## 结论

Minimum.lean 中 JungMinimum.unique2566 证明任意无重复的 13 元自然数列表，若与种子至少重合 11 项、子集和互异、所有元素至多 2566，则是种子的排列。minimum2567 对不同于种子的正整数集合推出存在元素至少为 2567。结合上级 FixedTotal.lean 的 FixedTotal.Jung13.regression 所证见证，局部最小最大项恰为 2567。全体 13 元集合的极值仍属另一问题。

split_pair 从交集按种子顺序取前 11 项。余下两项由大小排序，允许其中一项来自种子。BoundTable.coverage 验证任意这样的子列都在 78 个删除对之中。BoundCore.certify 先核对 x 的可行列表等于核心差集掩码在 0 至 2566 内的补集，再用原掩码及左右移位检查 y、y−x、x+y，唯一放行的是恢复原删除对。generate.py 是已有的证书生成器。重放直接读取 26 个 BoundRows 文件，每个文件验证三个核心，Lean 自行核对掩码、列表和行覆盖。保总和三项判据仅用于上界见证。

Entry.lean 中 JungEntry.entry_iff 形式化 Jung 定理 1 的高度部分。令 K(m)=(m+3)(m+4)/2，δ=u[K(m)]−24。对 m≥1、n≥3，u[n]−2+δ 严格小于 2u[n]−u[n−1]−u[n−2] 当且仅当 n≥K(m)+3。通过递推指针、3/2 增长界及 W 的单调性证明。高度条件与子集和互异需分别判定。第 3 节的持续碰撞要求特定带符号见证及区间不变量，尚未在此形式化。

## 本机重放

从 E:\Lean-Math-Lab 在 PowerShell 7 执行以下命令。需要项目内 .elan、固定依赖及 Python。-Full 将证书模块编译到独立 replay 目录，顺序检查 Coverage、FixedTotal、BoundCore、26 组证书、BoundTable、Minimum、Entry。

~~~powershell
pwsh -NoProfile -File .\fixed-total-audit\local-minimum\verify.ps1 -Full
~~~

实测退出码 0。coverage 无公理。certify、all_ok、unique2566、minimum2567、regression、thresholds、entry_iff 的输出均为 propext、Classical.choice、Quot.sound。
