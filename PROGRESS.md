# 2026-12-10 首轮实测
shenlePC，E 盘初始空余 1597943255040 字节。elan 4.5.0；Lean 4.19.0，提交 6caaee842e94。run.cmd 已成功构建并打印 knownGood 和 knownCollision 均不依赖公理。运行结果 (16, false)。Python 搜索 4136 个保序候选，hits=0，仅覆盖指定邻域。
下一批：先读 Notik (arXiv:2611.17360) 的 chamber 定义；区分搜索中改变子集和排序的候选与已知最优区域，再决定批次。
## 第二批 · 九元交集下的精确极值
种子 S=(285,433,510,550,570,581,587,590,592,593,594)。对所有与 S 不同且至少保留其中九项的 11 元正整数互异子集和集，最小可能的最大元素为 718。因而任何把 594 降低的构造必须替换至少三项。该约束横跨所有子集和排序，替换值可以移到任意位置。
证明：固定任一九元核心 B（共 55 种）。设 T 为它的 512 个子集和，D=T−T。加入 1≤x<y≤718 后，子集和分成 T、T+x、T+y、T+x+y。四组两两不交当且仅当 x、y、y−x、x+y 均不在 D。核心内部已无碰撞。按此充要条件逐核心穷尽；独立验证器直接插入两项，按整数位集检测重叠，并逐核心比较全部可行对。任意较小反例必含一个已检查的核心；大于 718 的候选不影响极小值。
输出：剔除种子并按集合去重后，在上限 718 内恰有 15 组，最大值均为 718。它们均为 {t,510,550,570,581,587,590,592,593,594,718}，t 取 285、287、288、290 至 300 或 302。排序确有变化：按升序编号，第 2 和第 11 项之和与第 3 和第 4 项之和比较，原集是 1027<1060；t=285 的见证是 1228>1120。
查重记录见 NOVELTY.md。此局部界未改变全局 f(11) 的公开上界。下一步避免继续扫描一项、二项替换；优先探索具有不同核心且符号关系可解释的构造。每次先查重。
形式证书 Overlap.witness718 已通过 Lean 4.19 内核检查，#print axioms 仅列标准公理 propext。其可复用引理 checked 证明按二进制位分组后每组至多一项即可推出原列表无重复。55 核心的下界与全部达到界的分类由上述有限证明和两个 Python 实现核验，尚未整体形式化。

## 第三批 · 718 局部下界已由内核验证
2026-12-10，shenlePC，run.cmd lower 退出 0。Lower.unique717 证明替换至多两项、各项 ≤717 的互异子集和集必与 seed 互为排列。Lower.exclude593 证明同邻域在各项 ≤593 时必有碰撞。TwoReplacements 删除任意两个不同种子元素并插回两个递增正整数，允许插回原项及任意排列；任意保留九项的 11 元集合均可如此表示。结合上一批的 718 见证得到精确局部极值。达到界的全部 15 个集合的分类仍为双算法有限验证。
Lower.lean 从有符号子集差位掩码的定义归纳导出真实碰撞见证，再证明四种差值测试的必要性。对每一对删除项，在 Lean 内由 decide 检查预筛后的整行覆盖，位 y 编码所有第二插入值；无需 Python 输入。11 个独立块包含 55 个九元核心。三个声明 core717、unique717、exclude593 的 #print axioms 均为 [propext, Classical.choice, Quot.sound]。Lower.lean SHA256 8A45BF29F663FA29F2EDB00B53996FAD72DA2CE6527DECDDA9897AD3002571FD。

## 第四批 · 718 处 15 族完整内核分类 + 三项替换与双禁忌带结构诊断
2026-12-11，shenlePC，接力完成并复核 `Class718.lean`（在 Codex 已生成的 15 族分类基础上补齐 `notSeed`、`seed_valid` 与合并 `Lower.unique717` 的全量总分类定理 `complete718`）。实测 `run.cmd class718` 退出码 0（耗时 29s，无 `sorry`/`admit`/`native_decide`）。
- **Lean 内核验证结果**：
  - `Class718.classification`：在 `TwoReplacements l` 下，`Attains l`（含 718、各项 ≤718、子集和互异）当且仅当 `∃ t ∈ params, l.Perm (family t)`。
  - `Class718.complete718`：在 `TwoReplacements l` 下，`(∀ z ∈ l, z ≤ 718) ∧ (sums l).Nodup` 当且仅当 `l.Perm seed ∨ ∃ t ∈ params, l.Perm (family t)`。
  - `Class718.realized`（15 族逐一成立）、`Class718.fifteen`（长度 15 且无重复）、`Class718.distinctClasses`（15 族两两互不为排列）、`Class718.notSeed`（均不与 `seed` 互为排列）。
  - `#print axioms`：`classification`/`complete718`/`realized` 均为 `[propext, Classical.choice, Quot.sound]`，`fifteen` 无公理依赖，`distinctClasses` 为 `[propext]`，`notSeed` 为 `[propext, Quot.sound]`。`Class718.lean` SHA256 `6B7C07C42CAF72F843BA39C9765FD4ACF54019E6FA6B424B9E426F96B1F1C068`。
- **双算法有限计算诊断（`probe3.py`，SHA256 `E55C06CB41931CED931CBA15F4E6F3F4B7214CC2D37BB877216BA8BB9FC920C4`，耗时 16.83s，未形式化）**：
  - 穷尽 $S_{11}$ 全部 165 个 8 元核心（三项替换）至上限 718，两套独立算法（位集扩展 vs 差集掩码）逐核完全一致：`≤717` 仍无任何非 `seed` 解；最小非 `seed` 最大元素仍锁死在 **718**；718 处共 18 个非 `seed` 解（原 15 个两项替换解 + 仅 3 个 overlap=8 新解，均含 718 且新增项由 $148 = a_1 - a_0$ 的倍数 `{148, 296, 444}` 构成，分别是删 `{285,570,581}` 换 `{148,296,718}`、删 `{285,433,570}` 换 `{148,296,718}`、删 `{285,570,581}` 换 `{296,444,718}`）。因此要把 594 降低至少需要替换 **四项**。
  - 跨维（$n = 5 \dots 15$）检验 Conway–Guy 集尾部核 $C_{n-2} = S_n \setminus \{a_0, a_1\}$：在全部 11 个维度上均成立双连续禁忌带 $[1, a_1 - a_0 - 1] \subseteq D(C_{n-2})$ 与 $[a_1 + 1, a_0 + a_1 - 1] \subseteq D(C_{n-2})$ 且 $a_0 + a_1 \notin D(C_{n-2})$。仅由两条不等式即解释了 $718 = 285 + 433$ 的来源，并精确区分 $3(a_1 - a_0) > a_1$（唯一锁死 $(a_0, a_1)$）与 $3(a_1 - a_0) = a_1$（$n = 5, 8, 12, 17, \dots$，由通用初等引理 $\{2d, 3d\} \mapsto \{d, 2d\}$ 产生同高度孪生解）。
- **查重与下一步判断**（详见 `NOVELTY.md`）：截至 2026-12-11 未见公开重复；未改变全局界 $526 \le f(11) \le 594$。不建议把 165 核三项替换简单复制成更大规模的 Lean `decide` 穷举；下一步优先推进**面向一般维数 $n$ 的 Conway–Guy 尾部双禁忌带挤压定理与 $\{2d, 3d\} \mapsto \{d, 2d\}$ 孪生判据**的 Lean 形式化（结构性证明，不靠单维穷举）。

## 第五批 · 一般维数 $n \ge 5$ 全维数结构定理形式化与开源发布打包
2026-12-11，shenlePC，完成全维数零穷举证明 `ConwayGuy.lean`、中央公理审计 `Audit.lean`、端到端验证脚本 `scripts/verify.py`、GitHub Actions CI（`.github/workflows/ci.yml`）、双语学术 README（`README.md` / `README.zh-CN.md`）、`LICENSE`（Apache-2.0）与 `CITATION.cff`。
- **Lean 内核验证结果（`ConwayGuy.lean`，零穷举、覆盖全部 $n \ge 5$）**：
  - `ConwayGuy.swap_3d_to_d`：通用 `{2d, 3d} ↦ {d, 2d}` 保子集和互异引理（公理 `[propext, Quot.sound]`）。
  - `ConwayGuy.cg_coverage`：对所有 $m \ge 0$ 与 $0 \le k \le m + 1$，偏置 $k$ 有符号子集和精确覆盖 $[L(m,k), R(m,k)]$（由两条三角数步进引理 `cgR_shift` 与逐项支配 `overlap_bound` 闭合）。
  - `ConwayGuy.band1_forbidden` / `ConwayGuy.band2_forbidden`：对所有 $n \ge 5$，尾部核 $C_{n-2}$ 完整覆盖双禁忌带 $[1, a_1 - a_0 - 1]$ 与 $[a_1 + 1, a_0 + a_1 - 1]$。
  - `ConwayGuy.tail_rigidity_dichotomy` / `ConwayGuy.tail_unique_non_step` / `ConwayGuy.tail_twin_exists`：全部 $n \ge 5$ 的精确二分刚性与孪生存在定理，并在 `cg_n11_params` / `cg_n12_step` 与 $n = 11$（718）和 $n = 12$（1164 步进孪生）对接。
- **全仓端到端验收**：见 `run.cmd all` / `python scripts/verify.py`（静态违禁词扫描 + 全 5 模块 `lake build` + `Audit.lean` 公理审查 + 全部 Python 独立验证脚本）。

## 第六批 · v1.0.1 严谨性与先例归功修订
2026-12-11，根据外部同行复核对论文（`paper/main.tex`）、代码注释（`ConwayGuy.lean`）及仓库文档（`README.md`、`README.zh-CN.md`、`NOVELTY.md`、`CITATION.cff`、`lakefile.toml`）完成三项修正（Lean 形式化内核定理与证明逻辑均未发现漏洞，无需改动证明）：
1. **递推下标修正**：修正正文中误写的 $p(n) = n - \operatorname{round}(\sqrt{2n})$（会导致 $u_3 = 3$ 而非 $4$），统一为精确形式 $r(n) = 1 + \operatorname{round}(\sqrt{2(n-1)})$、$p(n) = n - 1 - \operatorname{round}(\sqrt{2(n-1)})$（$n \ge 2$），与 `ConwayGuy.triStart` 定义完全一致。
2. **集合并表述补全不交前提**：摘要、引言与定理 1.3 的集合记法 $C_{n-2} \cup \{x, y\}$ 明确补充 $x, y \in \mathbb{N} \setminus C_{n-2}$（等价于 $|C_{n-2} \cup \{x, y\}| = n$），消除与 Lean 列表实现 `sums (y :: x :: cgTail n)` 之间的表述缝隙。
3. **先例归功与贡献重校准**：明确将偏置 $k$ 有符号子集和覆盖及双禁忌带（Proposition 1.2 / Theorem 2.4）归功于 **Lunnon (1988, *Math. Comp.* 50(181), Theorem 3.9)**，并引用 **OEIS A096858 / A276661** 中已知的 $n = 5, 8$ 同高度孪生解；论文标题与贡献聚焦于全维数两项扩展二分结论（含通用 $\{2d, 3d\} \mapsto \{d, 2d\}$ 交换引理）、Lunnon 界的独立 Lean 4 形式化，以及 $n = 11$ 跨 chamber 15 族完整内核分类。

## 第七批 · v1.0.2 Remark 4.2 区间补全与 AI 使用披露
2026-12-11，根据同行复核完成两项补充修正（Lean 形式化证明与 15 族分类定理不受影响）：
1. **Remark 4.2 补齐后半段排除理由**：原注记将 $x \ge 303$ 全部归因于 $x + 718$ 落入禁区，但 $D(C_9)$ 围绕 $2u_{11}$ 的连续禁区为 $[1021, 1287]$（例如 $583 + 718 = 1301 \notin D(C_9)$）。现改写为三段联合排除：$718 - x \notin [434, 717]$ 迫使 $x \ge 285$；$303 \le x \le 569$ 由 $x + 718 \in [1021, 1287] \subseteq D(C_9)$ 排除；$570 \le x \le 717$ 由 $x \in [434, 717] \subseteq D(C_9)$（Band 2）直接排除；再剔除 $286, 289, 301$ 得 15 族，并注明 Lean 内核直接检验全部四项差集测试。
2. **补充透明 AI 使用说明**：在论文第 6 节末尾及双语 README 中新增 AI 辅助披露（说明 OpenAI Codex 与 Google Antigravity 在探索脚本、Lean 4 形式化与 LaTeX 撰写中的辅助角色，以及由 Lean 4.19.0 内核与双算法独立复核、作者审阅并承担全部责任）。

## 第八批 · v1.1.0 高度 718 尺度刚性、八项重合无条件分类与七项重合无条件强制 `{148, 296, 592}`
2026-12-11 至 2026-12-12，shenlePC，在独立子目录 `research-718-scale/` 内结项五组全新 Lean 4.19.0 形式化成果（全部零 `sorry`/`admit`/`native_decide`/自定义公理，保持已提交 arXiv `submit/8510456` 的 `paper/` v1.0.2 归档不变）：
1. **七元核心尺度刚性与极小性（`research-718-scale/Scale.lean`）**：固定 $K = \{510,550,587,590,593,594,718\}$，加入 $\{d,2d,4d\}$ 或 $\{2d,3d,4d\}$（$\le 718$）必强制 $d=148$，第四插槽分别限定为 $\{433,581\}$ 与 $\{433\}$，且逐项删除 $K$ 中任一元均有反例（`Resonance.forcedScale`、`fourthSlot`、`eachCoordinateNeeded`，公理 `[propext, Quot.sound]`）。
2. **六元核心 + 双自由插槽恢复尺度与尖锐边界反例（`SixSlots.lean`、`Boundary.lean`）**：从 $K$ 任删一项后，单自由插槽（10 元）七种删法均存在 $d \ne 148$ 反例（`SharpSlots.oneSlotInsufficient`），而补满 11 元（双自由插槽 $\le 718$）全部重新强制 $d=148$（`SixSlots.restored`，`[propext, Classical.choice, Quot.sound]`）；另证七项重合高度 718 缺 `510` 反例（`SharpSlots.sevenCannotForceCore`）。
3. **八项重合高度 718 无条件完整分类（`EightRetained.lean`）**：不预设保留哪八项或倍数结构，Lean 内核完整证明恰为三组解（`EightRetained.allPermutations`、`positive`、`relaxed`、`forced`），且全部包含 $K$ 与 `148` 倍数块。
4. **模 148 剩余类精确刻画（`ResidueChamber.lean` + `seven_probe.py`）**：固定 $B=\{148,296,592,587,590,593,594,718\}$，三项在模 148 剩余类平移的充要判据恰为 $j \le k+1,\ i+2 \le j+k,\ i+j \ge 6$（6 格点，恰 2 个七项重合解；`ResidueChamber.chamber`/`sixCells`/`sevenInChamber`，`[propext, Quot.sound]`）；`seven_probe.py` 全 330 核双算法独立复核确仅此 2 解。
5. **七项重合无条件强制 `{148, 296, 592} ⊆ A`（`seven-proof/SevenScaleFinal.lean`）**：通过共享差集掩码等价引理（`MaskPilot.packed_correct`）与行分块覆盖（`Rows.lean`）逐核闭合全部 330 个七元核（169 个 718 基底冲突 + 161 个完整三插槽证书），无条件消去全部残余前提，最终定理 `SevenProof.seven_retained_forces_scale` 经 287 个本地 Lean 模块全量审计通过（`[propext, Classical.choice, Quot.sound]`）。
