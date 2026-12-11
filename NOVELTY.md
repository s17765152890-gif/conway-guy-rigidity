# 2026-12-10 · 第二批查重
每日进入计算前先记录精确命题、同义查询、最近原文、公开实现及其范围；如范围已覆盖或同线在做，换缺口。仅就已公开且检索到的材料判断。

命题：S 是 OEIS A276661 的 11 元 Conway–Guy 集。问在所有与 S 不同、至少保留 9 个 S 中元素的 11 元正整数互异子集和集中，最小最大元素是多少？等价于求 55 个九元核心的二元素扩展，取非原构造的次极小高度。允许任意子集和次序和无界替换幅度。
检索词：Conway–Guy, sum-distinct / dissociated / SSD sets, 11, 594, 593, 718, two replacements, overlap, fixed core, two-element extension, local rigidity, chamber optimality。
最近原文：Notik https://arxiv.org/abs/2611.17360 证明固定子集和排序下的最优性，逐区域穷尽到八维。Lunnon https://doi.org/10.1090/S0025-5718-1988-0917837-5 研究贪心序列及低维最优。Dyson https://github.com/pwdyson/erdos_1 的公开穷举为 n=10。https://oeis.org/A276661 登记 n=11 上界 594、其他维的构造和计算。https://arxiv.org/abs/2609.27941 给一般下界；代入 n=11 为 526（按公式复核）。形式化总问题已有否证，见 https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1.lean 。
具体缺口是跨排序的九元交集约束下，能否确定精确的次极小高度。以上公开材料和针对该命题的检索未见同范围结果或正在进行的同题项目。常规位集搜索和差集扩展准则早已通用。优先验证局部极值及达到界的构造。此判断不涵盖未公开工作，不断言全球首创。
备选 #242 在 10^18 内的一般存在性计算已被覆盖；本轮停止该路线。
第三批针对同一命题复查，以 718、Conway Guy、nine common elements、two replacement、distinct subset sums、Lean formalization、Dyson、Notik 等词联合检索，未见相同局部界的已有形式证明。最近原文、公开计算和同义表述见上。本批推进的是把既有双算法枚举提升为从子集和定义出发的内核定理；未改变 f(11) 全局上下界。

# 2026-12-11 · 第四批查重（718 完整 15 族分类 + 三项替换与双禁忌带结构缺口）
命题 A（本批已完成 Lean 内核证明）：在 11 元 Conway–Guy 集 S 的二项替换邻域（`TwoReplacements l`，即至少保留 9 个 S 中元素、允许任意重排与无界替换幅度）内，对全部满足 `∀ z ∈ l, z ≤ 718` 且子集和互异的集合完成充要分类：除 `seed` 自身外，恰有 15 个互不为排列的集合，全部取到最大值 718，形如 `t :: [510,550,570,581,587,590,592,593,594,718]`（`t ∈ {285,287,288,290..300,302}`），不存在第 16 个。
命题 B（本批结构诊断与后续候选）：(i) 在三项替换邻域（全部 165 个 8 元核心）内，非原集合解的最小最大元素仍为 718（`≤717` 仍无非 `seed` 解，718 处恰增 3 个新解，合计 18 个）；(ii) 对一般维数 n≥5 的 Conway–Guy 集 $S_n$，去掉最小两项后的尾部核 $C_{n-2}$ 普遍具备双连续禁忌带 $[1, a_1 - a_0 - 1]$ 与 $[a_1 + 1, a_0 + a_1 - 1]$，由此以初等不等式统一刻画 $3(a_1 - a_0) > a_1$ 时的唯一性与 $3(a_1 - a_0) = a_1$（$n = 5, 8, 12, 17, \dots$）时的同高度孪生解 $\{2d, 3d\} \mapsto \{d, 2d\}$。
检索词：`"2611.17360"`, `"Notik"`, `"Conway-Guy"`, `"718"`, `"302"`, `"three replacements"`, `"local rigidity"`, `"fixed core"`, `"Hamming"`, `"Bohman"`, `"tadamcz/erdos1"`, `"pwdyson/erdos_1"`, `A276661`, `A201052`, `A005318`。
核对到的最新公开材料：
- Notik (https://arxiv.org/abs/2611.17360)：以正对偶证书证明 Conway–Guy 与两族 Bohman 集合在各自固定子集和排序的 polyhedral chamber 内唯一最优，并确定 $f_R(n)=f_Z(n)$ 至 $n \le 8$；不覆盖跨排序的固定核替换刚性或 718 的 15 族分类。
- `tadamcz/erdos1` (https://github.com/tadamcz/erdos1) 与 Formal Conjectures `ErdosProblems/1.lean`：Lean 4 形式化否证 Erdős #1 渐近猜想 $N \gg 2^n$；不涉及有限维数 $f(11)$ 精确值或 $S_{11}$ 局部刚性。
- Dyson (https://github.com/pwdyson/erdos_1)：C++ 计算搜索，公开范围针对 A276661 的 $n=10$。
- Costa–Della Fiore (https://arxiv.org/abs/2609.27941)：一般下界（$n=11$ 为 526）。
- OEIS A276661 / A201052 / A005318 与 Bohman 构造：登记 $f(11) \le 594$（精确值仍未定）以及 Bohman 构造从 $n=12$ 起低于 Conway–Guy 上界 1164。
结论：截至 2026-12-11，在已查阅的公开论文、OEIS 与公开仓库中，未见与命题 A（15 族充要分类的 Lean 内核定理）或命题 B（跨排序三项替换仍锁死 718 及一般 $n$ 尾部双禁忌带挤压机制）重合的公开结果或正在进行的同线实现。此判断仅基于公开可检索材料，不排除未公开工作，且不改变全局界 $526 \le f(11) \le 594$。

# 2026-12-11 · 第五批查重与归功修订（v1.0.1）
命题 C（`ConwayGuy.lean`）：
- **归功更正**：对偏置 $k$ 有符号子集和的精确覆盖区间 $[L(m,k), R(m,k)]$ 及由此导出的顶部尾部双禁忌带 $[1, a_1 - a_0 - 1]$ 与 $[a_1 + 1, a_0 + a_1 - 1]$，可由 **Lunnon (1988, Math. Comp., Theorem 3.9)** 的有符号子集和谱界直接推出；此外 $n = 5$（`{3,6,11,12,13}`）与 $n = 8$（`{20,40,71,77,80,82,83,84}`）的单个同高度孪生解在 OEIS A096858 / A276661 已有记录。
- **本文实际贡献定位**：(1) 对 Lunnon (1988, Theorem 3.9) 区间覆盖与双禁忌带给出自包含的 Lean 4.19 内核形式化；(2) 建立对所有 $n \ge 5$、满足 $x, y \notin C_{n-2}$ 与 $0 < x < y < a_0(n) + a_1(n)$ 的 $n$ 元二项扩展精确二分定理与通用 `{2d, 3d} ↦ {d, 2d}` 替换引理（统一解释全部步进点 $p(n) = p(n-1)$ 处的孪生解）；(3) $n = 11$ 跨排序 55 核 718 完整 15 族 Lean 内核分类（以及独立双算法 3 替换诊断）。
- **同步修正**：正文中递推下标已修正为 $p(n) = n - 1 - \operatorname{round}(\sqrt{2(n-1)})$（Lean 代码原已正确）；集合并表述已补齐 $x, y \notin C_{n-2}$ 前提。截至 2026-12-11，就上述 (1)–(3) 组合贡献未见公开重合实现。

# 2026-12-11~12 · 第六批查重（`research-718-scale/`，v1.1.0 已结项扩展）
命题 D（全部由 Lean 4.19.0 内核验证，标准公理）：
1. 七元核心 $K = \{510,550,587,590,593,594,718\}$ 的尺度唯一性（强制 $d=148$）与逐坐标极小性（`Scale.lean`），以及任删一项后“单自由插槽不唯一 / 双自由插槽恢复 $d=148$”的尖锐边界（`SixSlots.lean`、`Boundary.lean`）。
2. 高度 718、恰保留八个 $S_{11}$ 元素的 11 元互异子集和集无条件完整分类（恰 3 族，`EightRetained.lean`）。
3. 固定 $B = \{148,296,592,587,590,593,594,718\}$ 时三项模 148 平移的精确三不等式充要判据 $j \le k+1,\ i+2 \le j+k,\ i+j \ge 6$（`ResidueChamber.lean`，独立全 330 核计算 `seven_probe.py` 确认高度 718 七项重合恰 2 解）。
4. **无条件七项重合尺度强制定理（`seven-proof/SevenScaleFinal.lean`）**：对任意最大项恰为 718、与 $S_{11}$ 恰重合 7 项的 11 元正整数互异子集和集 $A$，无任何核心或剩余类预设，Lean 4 证明 $\{148, 296, 592\} \subseteq A$。
检索词：`"718" "148" "296" "592" Conway Guy`, `"seven retained" "three shears"`, `"Conway Guy 718 433 three replacement rigidity"`, `"658" "698" distinct subset sums 148`, 对照 Lunnon (1988) §3.9/3.13/3.17、Bohman (1996)、Notik (arXiv:2611.17360)、Dyson (`pwdyson/erdos_1`) 与 OEIS A276661。
结论：截至 2026-12-12，在查阅的公开文献、OEIS 与公开仓库中未见上述高度 718 尺度刚性、八项重合无条件分类、模 148 剩余类判据及七项重合无条件强制 $\{148,296,592\} \subseteq A$ 的形式化或等价公开证明；常规子集和差集判定本身沿用标准方法；不改变全局界 $526 \le f(11) \le 594$，不排除未公开工作。
