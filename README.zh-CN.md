# Conway–Guy 局部刚性与精确分类（Lean 4 形式化）

[![CI](https://github.com/s17765152890-gif/conway-guy-rigidity/actions/workflows/ci.yml/badge.svg)](https://github.com/s17765152890-gif/conway-guy-rigidity/actions/workflows/ci.yml)
[![Lean 4.19.0](https://img.shields.io/badge/Lean-4.19.0-blue.svg)](https://lean-lang.org/)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-green.svg)](LICENSE)
[![Axioms: Standard Only](https://img.shields.io/badge/Axioms-Standard_Only-brightgreen.svg)](Audit.lean)

**[English README](README.md)** · **[预印本 PDF (`paper/main.pdf`)](paper/main.pdf)** · **[LaTeX 源码 (`paper/main.tex`)](paper/main.tex)**

**开放问题 §5(1)。** Henry Chan Jung 的构造在 13 维给出 2567 < 2810。Lean 已证明至多两项替换下的局部最小值为 2567，并验证整个偏移族的进入维数与持续碰撞定律。[证明与复核](fixed-total-audit/README.md) · [Jung 原文](https://doi.org/10.5281/zenodo.25101201)

**全维子集和互异。** 本仓库已形式化 Bohman 1996 年的定理 1。对每个自然数 $n$，Conway–Guy 第 $n$ 行的 $2^n$ 个子集和两两不同。`BohmanAudit.full_row` 给出了孪生构造定理所需的整行互异条件。运行 `lake build Bohman` 可单独复核。[证明源码](bohman-audit/Theorem1.lean) · [中文审计记录](bohman-audit/AUDIT.md)

**最大项为 718 的 11 元集合。** 在子集和互异的正整数集合中，与种子恰好重合 8 项时有三组解。恰好重合 7 项时，Lean 已证明必含 148、296、592。此时恰有两组解的计数来自独立计算。[分类与证书](research-718-scale/README.md)

本项目包含由 **Lean 4.19.0 内核**完整验证的形式化定理与可复现计算诊断：

1. **一般维数 $n \ge 5$ 的 Conway–Guy 尾部双禁忌带挤压与孪生二分定理**（[`ConwayGuy.lean`](ConwayGuy.lean)，纯归纳与代数证明，**零穷举**）。
2. **$n = 11$ 跨子集和排序、无界两项替换的精确局部极值（`718`）与完整 15 族分类定理**（[`Lower.lean`](Lower.lean)、[`Class718.lean`](Class718.lean)、[`Overlap.lean`](Overlap.lean)）。
3. **三项替换独立双算法计算诊断**（[`probe3.py`](probe3.py)，非 Lean 形式化）：在全部 165 个 8 元核心上，非原集合解的最小最大元素依然锁死在 `718`（说明把 `594` 降到 `≤ 593` 至少需要替换四项）。

全部 Lean 定理均直接由 Lean 4.19.0 内核检查，**零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理、零外部预言机**。

---

## 核心成果分级说明

### 1. 全维数二项扩展二分与 Lunnon 区间覆盖形式化（[`ConwayGuy.lean`](ConwayGuy.lean)，Lean 4 内核验证，零穷举）

记 Conway–Guy 序列 $u_0 = 0,\ u_1 = 1,\ u_n = 2 u_{n-1} - u_{p(n)}$（其中 $p(n) = n - r(n) = n - 1 - \operatorname{round}(\sqrt{2(n-1)})$，$r(n) = 1 + \operatorname{round}(\sqrt{2(n-1)})$，$n \ge 2$），第 $n$ 阶 Conway–Guy 集合为 $S_n = \{a_0(n) < a_1(n) < \dots < a_{n-1}(n) = u_n\}$，去掉最小两项得到顶部 $(n-2)$ 尾部核 $C_{n-2}$。对**任意 $n \ge 5$**：

- **双连续禁忌带（源自 Lunnon 1988 Theorem 3.9，本文提供自包含 Lean 4 形式化：`band1_forbidden`、`band2_forbidden`）**：区间 $[1,\ a_1(n) - a_0(n) - 1]$ 与 $[a_1(n) + 1,\ a_0(n) + a_1(n) - 1]$ 中的每一个整数，均为 $C_{n-2}$ 的两个子集和之差。
- **二项扩展精确二分定理（`tail_rigidity_dichotomy`、`tail_unique_non_step`、`tail_twin_exists`）**：对任意 $x, y \in \mathbb{N} \setminus C_{n-2}$ 且 $0 < x < y < a_0(n) + a_1(n)$，若 $n$ 元集 $C_{n-2} \cup \{x, y\}$ 子集和互异：
  1. 当 $p(n) \ne p(n - 1)$（一切非三角数步进点 $n \notin \{5, 8, 12, 17, 23, \dots\}$）时，**唯一强制 $(x, y) = (a_0(n), a_1(n))$**；
  2. 当 $p(n) = p(n - 1)$（恰在 $n = 5, 8, 12, 17, 23, \dots$）时，只可能为原解 $(a_0(n), a_1(n))$ 或同高度孪生解 $(a_1(n) - a_0(n), a_0(n))$，且由通用引理 `{2d, 3d} ↦ {d, 2d}`（`swap_3d_to_d`）保证只要 $S_n$ 互异，该孪生解必然成立（统一解释了 OEIS A096858 / A276661 中已知的 $n = 5, 8$ 孪生解）。

代入 $n = 11$ 即得 $a_0(11)=285,\ a_1(11)=433,\ a_0+a_1=718,\ p(11) \ne p(10)$，从概念上无搜索地解释了为何 `718` 是 $S_{11}$ 的局部刚性阈值。

### 2. $n = 11$ 跨排序两项替换完整分类（[`Lower.lean`](Lower.lean) + [`Class718.lean`](Class718.lean)，Lean 4 内核验证）

在 `TwoReplacements l`（删去 $S_{11}$ 任意两项并插回两个正整数、允许任意重排与跨 chamber 改变子集和次序）下：
- `Lower.unique717` / `Lower.exclude593`：各项 $\le 717$ 时唯一解为 `seed`；各项 $\le 593$ 时必有碰撞。
- `Class718.complete718` / `Class718.classification` / `Class718.fifteen` / `Class718.distinctClasses` / `Class718.notSeed`：各项 $\le 718$ 时，除 `seed` 外**恰有 15 个互不为排列的解**，全部取到 `718`：
  $$\{t, 510, 550, 570, 581, 587, 590, 592, 593, 594, 718\},\quad t \in \{285, 287, 288, 290 \dots 300, 302\}。$$

### 3. 高度 718 尺度刚性、八项重合完整分类与七项重合无条件强制（[`research-718-scale/`](research-718-scale/)，Lean 4，`v1.1.0` 新增）

- **七元核心尺度刚性与极小性（`Scale.lean`）**：在 $K = \{510,550,587,590,593,594,718\}$ 上加入 $\{d,2d,4d\}$ 或 $\{2d,3d,4d\}$（$\le 718$）必强制 $d = 148$，第四插槽仅容 `{433,581}` 或 `{433}`（`Resonance.forcedScale`/`fourthSlot`/`eachCoordinateNeeded`，公理 `[propext, Quot.sound]`）。
- **六元保留 + 双自由插槽恢复尺度与边界反例（`SixSlots.lean`、`Boundary.lean`）**：从 $K$ 任删一项后，单自由插槽（10 元）均存在 $d \ne 148$ 反例（`SharpSlots.oneSlotInsufficient`），而双自由插槽（11 元 $\le 718$）在全部七种删法下重新强制 $d = 148$（`SixSlots.restored`）；`SharpSlots.sevenCannotForceCore` 给出缺 `510` 的七项重合高度 718 反例。
- **八项重合无条件完整分类（`EightRetained.lean`）**：不预设核心或倍数关系，Lean 内核证明最大项恰为 718、与 $S_{11}$ 恰重合 8 项的 11 元互异子集和集恰为 3 类（`EightRetained.allPermutations`、`positive`、`relaxed`、`forced`），均含 $K$ 与 `148` 倍数块。
- **模 148 剩余类精确刻画（`ResidueChamber.lean` + `seven_probe.py`）**：固定 $B = \{148,296,592,587,590,593,594,718\}$，对 `510,550,581` 按 148 平移 $(66+148i, 106+148j, 137+148k)$，充要条件恰为 $j \le k+1,\ i+2 \le j+k,\ i+j \ge 6$（6 个格点，恰 2 个七项重合；`seven_probe.py` 全 330 核计算确认仅有此 2 解）。
- **七项重合无条件强制 `{148, 296, 592} ⊆ A`（`seven-proof/SevenScaleFinal.lean`）**：不预设任何核心、剩余类或倍数结构，对全部 $\binom{11}{7} = 330$ 个七元核闭合验证（287 个 Lean 证明模块全量静态洁净），`SevenProof.seven_retained_forces_scale`（公理 `[propext, Classical.choice, Quot.sound]`）无条件证明任意最大项恰为 718、与 $S_{11}$ 恰重合 7 项的 11 元正整数互异子集和集必含 `148`、`296`、`592`。

### 4. 双算法有限诊断（[`probe3.py`](probe3.py)、[`research-718-scale/seven_probe.py`](research-718-scale/seven_probe.py)，Python 验证，未形式化）

- `probe3.py`：对全部 165 个 8 元核（上限 718），两套独立算法一致确认 $\le 717$ 无非 `seed` 解（降下 `594` 至少需换 4 项）；718 处 3 个八项重合解已在 `EightRetained.lean` 中完成形式化分类。
- `seven_probe.py`：对全部 330 个 7 元核（高度 718，161 核与 718 兼容）枚举得且仅得 2 组解：`{148,296,510,581,587,590,592,593,594,698,718}` 与 `{148,296,550,581,587,590,592,593,594,658,718}`。

*(注：`paper/main.pdf` 对应已提交 arXiv `submit/8510456` 的 `v1.0.2` 归档稿；`v1.1.0` 新增 `research-718-scale/` 已结项形式化成果，不改动 `v1.0.2` 预印本源码。)*

---

## 严格边界声明

- 本项目**不改变**全局界 $526 \le f(11) \le 594$。
- Erdős #1 的渐近猜想已由他人否证并形式化（Formal Conjectures `1.lean`、`tadamcz/erdos1`）；本项目研究的是有限维结构与局部刚性。
- 查重记录见 [`NOVELTY.md`](NOVELTY.md)，进展与复现记录见 [`PROGRESS.md`](PROGRESS.md)。
- **AI 辅助使用说明**：本项目在探索性 Python 搜索脚本、证明结构整理、Lean 4 形式化与 LaTeX 撰写过程中使用了 AI 编程与推理助手（OpenAI Codex 与 Google Antigravity）。所有主要数学结论均由 Lean 4.19.0 内核从零独立验证且仅依赖标准公理（见 `Audit.lean`），三项替换有限诊断由两套独立算法交叉复核（`probe3.py`），作者已全面审核全部数学表述、先例归属与代码，并对成果承担全部责任。

---

## 一键复现与公理审计

```bash
python3 scripts/verify.py
```

Windows 用户也可直接运行 `run.cmd all`（或分模块运行 `run.cmd conwayguy` / `run.cmd lower` / `run.cmd class718` / `run.cmd audit`）。
