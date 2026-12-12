# Henry Chan Jung 的 13 元局部极值与进入维数

2026-12-12，本机 Lean 4.19.0。构造、原始计算结果和进入维数定律归 Henry Chan Jung，见 [Two Changes to Conway–Guy Sets Below Shen’s Bound](https://doi.org/10.5281/zenodo.25101201) 第 1、2、4 节。所核对 PDF 的 MD5 为 5f94c8b0cbe5ba174da821263311cb06，与 Zenodo 元数据一致。[Shen 预印本 v1](https://arxiv.org/abs/2612.17291v1) 的相关问题是 §5(1)。此前独立计算核对记录来自项目交接。本目录提供 Lean 形式化和重放入口。

## 结论

Minimum.lean 中 JungMinimum.unique2566 证明任意无重复的 13 元自然数列表，若与种子至少重合 11 项、子集和互异、所有元素至多 2566，则是种子的排列。minimum2567 对不同于种子的正整数集合推出存在元素至少为 2567。结合上级 FixedTotal.lean 的 FixedTotal.Jung13.regression 所证见证，局部最小最大项恰为 2567。全体 13 元集合的极值仍属另一问题。

split_pair 从交集按种子顺序取前 11 项。余下两项由大小排序，允许其中一项来自种子。BoundTable.coverage 验证任意这样的子列都在 78 个删除对之中。BoundCore.certify 先核对 x 的可行列表等于核心差集掩码在 0 至 2566 内的补集，再用原掩码及左右移位检查 y、y−x、x+y，唯一放行的是恢复原删除对。generate.py 是已有的证书生成器。重放直接读取 26 个 BoundRows 文件，每个文件验证三个核心，Lean 自行核对掩码、列表和行覆盖。保总和三项判据仅用于上界见证。

Entry.lean 中 JungEntry.entry_iff 形式化 Jung 定理 1 的高度部分。令 K(m)=(m+3)(m+4)/2，δ=u[K(m)]−24。对 m≥1、n≥3，u[n]−2+δ 严格小于 2u[n]−u[n−1]−u[n−2] 当且仅当 n≥K(m)+3。通过递推指针、3/2 增长界及 W 的单调性证明。高度条件与子集和互异需分别判定。第 3 节的持续碰撞已由 Persistence.lean 中的 JungPersistence.persistent_collision 证明。

## 本机重放

从 E:\Lean-Math-Lab 在 PowerShell 7 执行以下命令。需要项目内 .elan、固定依赖及 Python。-Full 将证书模块编译到独立 replay 目录，顺序检查 Coverage、FixedTotal、BoundCore、26 组证书、BoundTable、Minimum、Entry、Persistence。

~~~powershell
pwsh -NoProfile -File .\fixed-total-audit\local-minimum\verify.ps1 -Full
~~~

实测退出码 0。coverage 无公理。certify、all_ok、unique2566、minimum2567、regression、thresholds、entry_iff、persistent_collision 的输出均为 propext、Classical.choice、Quot.sound。


## 第 3 节的递推证明

构造和持续碰撞定律归 Henry Chan Jung。对每个 m≥1，从 N(1)=20 或 N(m)=K(m+1)+4（m≥2）开始，所有 n≥N(m) 的替换列表都出现子集和碰撞。该结论给出有效维数的上限。更早的维数是否已碰撞，需要另证。

本次形式化用同一条系数更新处理普通步与跳跃步。令 B 的系数为 1、A 的系数为 −1。在 p(n) 处减一，再给新下标 n 赋 1。普通步将 1 变为 0，跳跃步将 0 变为 −1。系数和维持 1，带符号差值由 Conway–Guy 递推保持，且 0 和 2 始终不参与。

跨偏移归纳只需直接检查 20 维起始见证。令 k=K(m+1)，r=K(m+2)。将第 m 组见证推进到 r+2 维。此后两次普通步把 k+1、k+2 两个系数清零。在 r+4 维向这两个位置依次填入 −1 和 1，系数和保持不变，差值增量恰为 u[k+2]−u[k+1]=2(u[k]−u[K(m)])。新指针已到 k+3，故这次修改保留后续递推所需条件。由此得到下一组起始见证。详见 next_witness、all_starts。
