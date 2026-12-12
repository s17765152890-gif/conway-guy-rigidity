# Bohman §2 对照与审计（2026-12-12）

从仓库根目录运行 `lake build Bohman`，再运行 `lake env lean bohman-audit/Theorem1.lean`。最终定理 theorem1 和 full_row 的公理输出均为 propext、Classical.choice、Quot.sound。

relation_iff 的参数是任意整数列表 d 与任意目标值 t，等价两侧均要求长度相同，且至少一个坐标非零。左侧按每个非空后缀取和，右侧 smooth 0 v 表示从虚拟坐标 0 起步、每次相邻坐标之差属于 [-1,1]。inverse_left / inverse_right 证明两个映射互逆；nonzero_iff 排除零向量混入。t=0 是零关系，t≠0 也可用于差集。整数有限求和换序属于已有数学。

## 原文和本地下标

Bohman, Proc. AMS 124 (1996), 3627–3636，§2 Theorem 1 对每个正整数 n 断言 S_n 的子集和两两不同。b(j) 为 sqrt(2(j−1)) 的最近整数；d(1)=1，对 j>1，d(j) 是此前 b(j) 项之和。S_n 取 d(1),…,d(n) 的所有非空后缀和。[原文 DOI](https://doi.org/10.1090/S0002-9939-96-03653-2)；[可读全文](https://paperzz.com/doc/7619964/a-sum-packing-problem-of-erd%CB%9Dos-and-the-conway)。

本地 cgU 以 0,1 起步。j≥2 时 cgR j 的三角阈值比 b(j) 大 1，cgP j=j−cgR j；从 u(j)=2u(j−1)−u(cgP j) 作一次差，即得到上述 d 递推。这里 d(j)=u(j)−u(j−1)。row_indices 已对任意整值 u、起点 a、长度 n 证明，连续差的后缀依次等于 u(a+n)−u(a+k)，0≤k<n。从 a=0 代入，S_2 是 {2,1}。公开全文在传统构造处另印有 u(n+1)−u(i), 1≤i≤n，这会给出 {3,2}，与同节 S_2 冲突。本次依照三步定义、例表及望远镜恒等式；最近整数与本地三角阈值的全称等价尚未在本文件形式化。

本地 cgTailAux n N 按 u(n)−u(N−1),…,u(n)−u(0) 的顺序列出。cgTail n 取 N=n−2，因此在本文件的顺序中应取全行的前 n−2 项，再反转。尾部子集和差的符号系数可按相反顺序放回全行、末尾补两个零；对应前缀系数最后两步不变。因此 relation_iff 的任意目标 t 版本可复用，但逆向必须保留这两个零步的约束。下文的 cgTail_diff 直接对截断列表取差。

## 查重范围

检索了 Conway–Guy / Bohman / sum packing / distinct subset sums / signed relation / smooth vector / dissociated set / subset-weight injectivity 等表述。Lean Pool 的[固定版本](https://github.com/LeanPool/lean-pool/blob/babbe95b04ae2cbf4d160ff0345690cd64832e20/LeanPool/BooleanIsoperimetry/ConwayGuyOrderBridge.lean)及[可读 main 版](https://raw.githubusercontent.com/LeanPool/lean-pool/main/LeanPool/BooleanIsoperimetry/ConwayGuyOrderBridge.lean)明确把全行互异作为外部输入；其正负支撑、相邻权重间隙工具与本次的累计系数互逆是不同接口。[Rigidity](https://raw.githubusercontent.com/LeanPool/lean-pool/main/LeanPool/BooleanIsoperimetry/ConwayGuyRigidity.lean)针对归一化室内刚性。[Formal Conjectures #1](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/1.lean)可提供一般集合的子集和单射定义；一般极值界的量词与指定序列的全行结论不同。Mathlib 在线文档和 [AlexeyMilovanov/BooleanIsoperimetry](https://github.com/AlexeyMilovanov/BooleanIsoperimetry) 的公开检索未定位等价的全 n 定理；上游递归源码树接口未能读取，检索不是逐文件穷尽。以上不构成形式化优先权结论。

## 2026-12-12 断点续验

TailBridge.lean 的 diff_smooth 对任意自然数列表和任意整数 t 建立项目原有 sums 的差集与平滑向量点积的双向等价。cgTail_diff 直接作用于原有 cgTail n，保留其列表顺序。这里相邻差取「本项减下一项」，末项减零，因此坐标可为负；这种写法直接对截断列表计算，不需在全行补零。t=0 时允许两次取同一个子集，故判断互异仍需 SuffixBridge 的非零关系条件。

Window.lean 已证明 b 的三角块、g(i)=i−b(i) 单调、b(g(i))<b(i)（i≥2），以及 i≤c(s) 当且仅当 g(i)≤s。double_jump 对每个 k≥2 取 i=T(k)+2，同时确定 c(g(i)−1)=i−2、c(g(i))=i。证明来自相邻两块的端点，未用有限扫描。

公开查重补记：以 Bohman、Conway Guy、distinct subset sums、all n 和 Lean formalization 组合查找。[Lean Pool 源码](https://raw.githubusercontent.com/LeanPool/lean-pool/main/LeanPool/BooleanIsoperimetry/ConwayGuyOrderBridge.lean)已有全行互异假设接口；[open-problems-lab](https://github.com/BrettKnox/open-problems-lab) 报告有限维计算；[尾部扩张预印本](https://arxiv.org/abs/2612.17291)给出禁带与扩张二分。此次检索未定位到可直接导入的全维互异证明。

## 2026-12-12　§2 Claim 2 正系数分支

Claim2.lean 按论文的 1 起始下标定义 d(j)=u(j)−u(j−1)、局部向量 x、倒序消元 w 和修正系数 rho。右端以零向量开始。x_orthogonal 使用项目 cgU_rec_add 证明实际序列上的正交性。w_dot、update_preserves_dot 和 right_agreement 分别证明各步点积为零、更新保持点积、从当前下标到 m 与 v 一致。

claim2_list 对任意整数向量 v、2≤t≤m 和区间 [t,m] 内全部为正的 rho，推出从虚拟坐标 0 开始的坐标列表不满足 SuffixBridge.smooth。below_front 用截断的前缀和表示 w 在 t 左侧的值。当 g(m)<t，upper_edge 给出坐标 t−1 到 t 的增量恰为 2 rho(t)，包括 t=m。当 t≤g(m) 且 t≥3，取 k=b(t)、p=start(k+1)、s=g(p)−1；jump_in_range 给出 g(t)−1≤s、s+1<t、t<p≤m，窗口右端由 p−2 跳到 p。drop_pair 分别把正性假设应用于 p−1 和 p。t=3 时 k=2、p=5、s=1，两项为 4、5。t=2 的低端由 c(0)=0、c(1)=3 得 w(1)≤−2 且 w(0)=0。[Bohman 原文 §2](https://doi.org/10.1090/S0002-9939-96-03653-2)

查重沿用 [Lean Pool 的全行互异外部假设](https://raw.githubusercontent.com/LeanPool/lean-pool/main/LeanPool/BooleanIsoperimetry/ConwayGuyOrderBridge.lean)。另核对了 [Mapika PR #40376 源码](https://github.com/lefttosolve2/open-math-agents/pull/40376/files)的 stop_impossible 声明。它取 f,r : ℕ → ℕ，要求 f(0)=f(n−1)=0，另有能量等式等假设；本次直接处理整数坐标，复用本地 Window.double_jump。


## 2026-12-12　§2 Claim 1 末段正性

Claim1.lean 中 claim1 证明：Smooth m v 且 v(m)>0 时，对 g(m)≤i≤m 均有 rho(v,m,i)>0。末端 rho_m=v(m)。在 g(m)≤i<m 上用 below_front 展开相邻两个尾和，相减得 rho_i=2 rho_(i+1)+v(i)−v(i+1)。平滑性给出 v(i+1)−v(i)≤1，整系数的正性遂由 m 倒推至 g(m)。terminal_window_not_smooth 直接调用 claim2_list，消去末段的系数正性前提。


## 2026-12-12　Claim 3 与全维互异

[原文 §2，第 3633 页](https://paperzz.com/doc/7619964/a-sum-packing-problem-of-erd%CB%9Dos-and-the-conway)在最后零点处分情况。Claim3.lean 在 a=g(t)−1 处截断。取最后一个非正系数的位置 t−1。由 Claim 1 得 t≤g(m)。令 z=v−w_t，消元保持点积。双跳和逐步下降给出 z(a)<0 且 a 之后各项非正；到 a 为止 z 与 v 相同。a=0 会与 z(0)=0 矛盾。

neg_end 给出点积上界 dot(a,z)<d(a+1)。证明用到前一项至多为 0、前两项位置上的值至多为 1，结合 low_end（原文 Lemma 3 的单侧版本）并单独处理短前缀。tail_cost 证明截断以后的点积贡献等于零或至多为 −d(a+1)。前者用低维归纳，后者使全点积严格为负。claim3 接受低维归纳假设 Prior。signed_end 用强归纳消去 Prior，正系数分支由 Claim 2 处理，负末项整体取反。smooth_kernel 再逐项去除尾零。row_free 通过 relation_iff 排除全行的非平凡有符号零关系。

Theorem1.lean 的 BohmanAudit.theorem1 对所有自然数 n 证明 (sums (cgTailAux n n)).Nodup。该列表按 j=n−1,…,0 取 cgU n−cgU j，空行也成立。full_row 在 n≥2 时给出项目 tail_twin_exists 使用的顺序。这里采用项目的三角阈值定义。最近整数根式写法与阈值的独立等价仍沿用上文的数学对应。此次工作是 Bohman 已知结论的 Lean 形式化。
