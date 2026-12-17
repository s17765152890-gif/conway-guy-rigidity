# Conway–Guy Rigidity (Lean 4)

[![CI](https://github.com/s17765152890-gif/conway-guy-rigidity/actions/workflows/ci.yml/badge.svg)](https://github.com/s17765152890-gif/conway-guy-rigidity/actions/workflows/ci.yml)
[![Lean 4.19.0](https://img.shields.io/badge/Lean-4.19.0-blue.svg)](https://lean-lang.org/)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-green.svg)](LICENSE)
[![Axioms: Standard Only](https://img.shields.io/badge/Axioms-Standard_Only-brightgreen.svg)](Audit.lean)
[![Paperlane Lean: builds](https://pragyaangaur.dev/paperlane/lean/s17765152890-gif/conway-guy-rigidity.svg)](https://pragyaangaur.dev/paperlane/lean/s17765152890-gif/conway-guy-rigidity.html)

**[中文文档 (README.zh-CN.md)](README.zh-CN.md)** · **[Preprint PDF (`paper/main.pdf`)](paper/main.pdf)** · **[LaTeX Source (`paper/main.tex`)](paper/main.tex) · [Revision 3 draft and proof supplement](paper/v3/README.md)**

**Two replacements, §5(1).** Henry Chan Jung’s construction gives 2567 < 2810 at dimension 13. The Lean proofs establish the sharp local minimum over all 78 cores and the entry dimension and persistent-collision bound for every offset in his family. [Proofs and reproduction](fixed-total-audit/README.md) · [Jung’s paper](https://doi.org/10.5281/zenodo.25101201)

**Distinct subset sums for every dimension.** The Lean proof of Bohman’s 1996 Theorem 1 establishes that all $2^n$ subset sums of each Conway–Guy row are distinct. The declaration `BohmanAudit.full_row` supplies the row hypothesis of the twin theorem. [Proof guide and commands](bohman-audit/README.md) · [Lean source](bohman-audit/Theorem1.lean)

This repository studies **distinct subset sums** (also called **sum-distinct** or **dissociated sets**), the **Conway–Guy sequence**, and a local question related to **Erdős Problem #1** and **OEIS A276661**. For the 11-element Conway–Guy set, among different sum-distinct sets obtained by replacing at most two elements, the least possible maximum is **718**, attained by exactly **15 sets**. This is a local classification, not a determination of the global optimum for 11 elements.

Machine-checked **Lean 4** proofs establishing:

1. **An all-$n$ ($n \ge 5$) structural rigidity and twin-dichotomy theorem** for Conway–Guy tails (proved purely by induction and arithmetic, with zero enumeration).
2. **The exact cross-chamber local extremum (`718`) and complete 15-class classification** under arbitrary two-element replacements of the 11-element Conway–Guy set $S_{11} = \{285, 433, 510, 550, 570, 581, 587, 590, 592, 593, 594\}$.
3. **Height-`718` scale rigidity, unconditional overlap-8 classification, residue-chamber characterization, and unconditional overlap-7 scale forcing (`{148, 296, 592} ⊆ A`)** formalized in Lean 4 (`research-718-scale/`, added in `v1.1.0`).
4. **Reproducible dual-verified computational diagnostics** showing that under three-element replacements (165 cores), no non-seed sum-distinct set exists below `718`, and at exact overlap 7 and height `718` (330 cores) exactly two sets exist.

*(Note: `paper/main.pdf` corresponds to the archived `v1.0.2` preprint submitted to arXiv `submit/8510456`; `v1.1.0` adds the completed `research-718-scale/` formalizations without altering the `v1.0.2` manuscript.)*

All Lean theorems are verified directly by the Lean 4.19.0 kernel with **no `sorry`, no `admit`, no `native_decide`, no custom axioms, and no external oracles**.

---

## 1. Mathematical Overview & Main Results

A finite set of positive integers $A$ is **sum-distinct** (or *dissociated*) if all $2^{|A|}$ subset sums of $A$ are pairwise distinct. Let $f(n)$ denote the minimum possible maximum element of an $n$-element sum-distinct set of positive integers ([OEIS A276661](https://oeis.org/A276661)).

The Conway–Guy sequence $u_0 = 0,\ u_1 = 1,\ u_n = 2u_{n-1} - u_{p(n)}$ ([OEIS A005318](https://oeis.org/A005318)), where $p(n) = n - r(n) = n - 1 - \operatorname{round}(\sqrt{2(n-1)})$ and $r(n) = 1 + \operatorname{round}(\sqrt{2(n-1)})$ ($n \ge 2$), produces the $n$-element Conway–Guy set:
$$S_n = \{u_n - u_{n-1},\ u_n - u_{n-2},\ \dots,\ u_n - u_0\} = \{a_0(n) < a_1(n) < \dots < a_{n-1}(n) = u_n\}.$$
For $n = 11$, $u_{11} = 594$ gives the public upper bound $f(11) \le 594$ while the exact value of $f(11)$ remains open ([OEIS A201052](https://oeis.org/A201052)).

### Result A — All-$n$ Tail Extension Dichotomy & Formalized Lunnon Bounds (`ConwayGuy.lean`, Lean 4, zero enumeration)

Let $C_{n-2} = S_n \setminus \{a_0(n), a_1(n)\}$ denote the top $(n - 2)$ elements of $S_n$. For **every $n \ge 5$**:

- **Double Forbidden Bands, after Lunnon (1988, Theorem 3.9) (`band1_forbidden`, `band2_forbidden`)**: Self-contained Lean 4 formalization of the Lunnon-type signed subset-sum interval bounds showing that every integer in
  $$[1,\ a_1(n) - a_0(n) - 1] \quad \text{and} \quad [a_1(n) + 1,\ a_0(n) + a_1(n) - 1]$$
  is a difference of two subset sums of $C_{n-2}$.
- **Sharp Two-Element Extension Dichotomy (`tail_rigidity_dichotomy`, `tail_unique_non_step`, `tail_twin_exists`)**: For any $x, y \in \mathbb{N} \setminus C_{n-2}$ with $0 < x < y < a_0(n) + a_1(n)$ such that the $n$-element set $C_{n-2} \cup \{x, y\}$ is sum-distinct:
  1. If $p(n) \ne p(n - 1)$ (all $n \ge 5$ outside the triangular transition points $n \notin \{5, 8, 12, 17, 23, \dots\}$), then **$(x, y) = (a_0(n), a_1(n))$ uniquely**.
  2. If $p(n) = p(n - 1)$ ($n = \binom{k}{2} + 2 \in \{5, 8, 12, 17, 23, \dots\}$), then **either $(x, y) = (a_0(n), a_1(n))$ or $(x, y) = (a_1(n) - a_0(n), a_0(n))$**. Moreover, by the universal `{2d, 3d} ↦ {d, 2d}` swap lemma (`swap_3d_to_d`), this same-height twin is guaranteed to be sum-distinct whenever $S_n$ is sum-distinct (unifying the known twins at $n = 5, 8$ in OEIS A096858 / A276661).

Instantiating at $n = 11$ yields $a_0(11) = 285$, $a_1(11) = 433$, $a_0(11) + a_1(11) = 718$, and $p(11) = 6 \ne 5 = p(10)$, giving a **conceptual, zero-search explanation** of why `718` emerges as the exact rigidity threshold for $S_{11}$.

### Result B — Complete Cross-Chamber Two-Replacement Classification for $S_{11}$ (`Lower.lean`, `Class718.lean`, `Overlap.lean`, Lean 4)

Allowing **arbitrary permutations, unbounded replacement magnitudes, and changes in subset-sum ordering (crossing polyhedral chambers)**, let `TwoReplacements l` denote any 11-element list obtained by deleting two distinct elements from $S_{11}$ and inserting two positive integers $0 < x < y$ (equivalently, retaining at least 9 elements of $S_{11}$):

- **Exact Local Lower Bound (`Lower.unique717`, `Lower.exclude593`)**: Any sum-distinct `TwoReplacements l` with $\max(l) \le 717$ is a permutation of $S_{11}$. In particular, no sum-distinct `TwoReplacements l` has $\max(l) \le 593$.
- **Complete Classification at `718` (`Class718.complete718`, `Class718.classification`, `Class718.fifteen`, `Class718.distinctClasses`, `Class718.notSeed`)**: Every sum-distinct `TwoReplacements l` with $\max(l) \le 718$ is a permutation of either $S_{11}$ or one of **exactly 15** pairwise non-permutable sets (none equal to $S_{11}$), all attaining $\max = 718$:
  $$\{t,\ 510,\ 550,\ 570,\ 581,\ 587,\ 590,\ 592,\ 593,\ 594,\ 718\},\qquad t \in \{285, 287, 288, 290, \dots, 300, 302\}.$$
  In particular, the $t = 285$ witness changes the subset-sum ordering relative to $S_{11}$ ($a_2 + a_{11} = 510 + 718 = 1228 > 1120 = 550 + 570 = a_3 + a_4$, vs. $433 + 594 = 1027 < 1060 = 510 + 550$ in $S_{11}$).

### Result C — Height-`718` Scale Rigidity, Overlap-8 Classification & Overlap-7 Scale Forcing (`research-718-scale/`, Lean 4, `v1.1.0`)

Extending the `v1.0.2` diagnostics into formal Lean 4 theorems at height `718` (all verified with standard axioms only, zero `sorry`/`admit`/`native_decide`):

- **Unconditional Overlap-8 Classification (`EightRetained.lean`)**: For any 11-element sum-distinct set of positive integers with maximum `718` sharing **exact overlap 8** with $S_{11}$ (no presupposed core or multiple structure), `EightRetained.allPermutations` and `EightRetained.positive` prove that the **only** three solutions (up to permutation) are the three sets:
  - drop `{285, 570, 581}` → add `{148, 296, 718}`
  - drop `{285, 433, 570}` → add `{148, 296, 718}`
  - drop `{285, 570, 581}` → add `{296, 444, 718}`
  All three contain the 7-element core $K = \{510, 550, 587, 590, 593, 594, 718\}$ and a $148$-multiple block (`{148, 296, 592}` or `{296, 444, 592}`).
- **Core Scale Rigidity & Sharp Slot Boundaries (`Scale.lean`, `SixSlots.lean`, `Boundary.lean`)**:
  - Over $K$ (`Resonance.forcedScale`, `fourthSlot`, `eachCoordinateNeeded`), adding `{d, 2d, 4d}` or `{2d, 3d, 4d}` ($\le 718$) forces $d = 148$, restricts the fourth slot to `{433, 581}` or `{433}` respectively (the collision $581+550+587+718 = 510+594+9\cdot 148$ rules out `581` for `{2d,3d,4d}`), and deleting any coordinate of $K$ admits $d \ne 148$ counterexamples at size 10 (`SharpSlots.oneSlotInsufficient`).
  - Restoring size 11 with **two** free positive slots $\le 718$ restores forced scale $d = 148$ for every 6-element subset of $K$ (`SixSlots.restored`).
  - Overlap 7 cannot force all of $K$: `SharpSlots.sevenCannotForceCore` verifies the overlap-7 height-718 witness `{148, 296, 550, 581, 587, 590, 592, 593, 594, 658, 718}` missing `510`.
- **Mod-148 Residue Chamber (`ResidueChamber.lean`)**: Fixing $B = \{148, 296, 592, 587, 590, 593, 594, 718\}$ and translating `510, 550, 581` by multiples of `148` as $(66+148i, 106+148j, 137+148k)$ inside $[1, 718]$, `ResidueChamber.chamber` / `sixCells` / `sevenInChamber` prove sum-distinctness holds iff $j \le k + 1$, $i + 2 \le j + k$, and $i + j \ge 6$ (6 lattice cells, exactly 2 with overlap 7: `(510, 698, 581)` and `(658, 550, 581)`).
- **Unconditional Overlap-7 Scale Forcing (`seven-proof/SevenScaleFinal.lean`)**: Without assuming any core, residue class, or multiple block, `SevenProof.seven_retained_forces_scale` proves across all $\binom{11}{7} = 330$ seven-element cores (169 base-rejected with `718`, 161 closed via shared-mask & row-split Lean kernel certificates across 287 audited modules) that **every** 11-element sum-distinct set $A$ of positive integers with $\max(A) = 718$ and $|A \cap S_{11}| = 7$ satisfies:
  $$\{148,\ 296,\ 592\} \subseteq A.$$

### Result D — Dual-Verified Finite Diagnostics (`probe3.py`, `research-718-scale/seven_probe.py`, Python, *not formalized in Lean*)

- **Three-replacement lower bound (`probe3.py`)**: Exhausting all $\binom{11}{8} = 165$ eight-element cores of $S_{11}$ up to cap `718` with two independent algorithms shows **no non-seed sum-distinct set exists with $\max \le 717$** (forcing at least 4 replacements to improve upon `594`; the 3 height-`718` overlap-8 solutions are now formally classified in `EightRetained.lean`).
- **Full overlap-7 height-`718` enumeration (`research-718-scale/seven_probe.py`)**: Exhausting all $\binom{11}{7} = 330$ seven-element cores at exact height `718` (161 compatible with `718`) yields exactly **2** solutions: `{148, 296, 510, 581, 587, 590, 592, 593, 594, 698, 718}` and `{148, 296, 550, 581, 587, 590, 592, 593, 594, 658, 718}` (both matching `ResidueChamber.sevenInChamber`).

---

## 2. Theorem Index & Axiom Audit

Every declaration below is checked by [`Audit.lean`](Audit.lean) and enforced by [`scripts/verify.py`](scripts/verify.py) in CI:

| Module | Lean Declaration | Statement Summary | Axioms |
| :--- | :--- | :--- | :--- |
| [`ConwayGuy.lean`](ConwayGuy.lean) | `ConwayGuy.swap_3d_to_d` | Universal `{2d, 3d} ↦ {d, 2d}` swap preserves distinct subset sums | `propext`, `Quot.sound` |
| [`ConwayGuy.lean`](ConwayGuy.lean) | `ConwayGuy.cg_coverage` | Formalization of Lunnon (1988, Thm. 3.9) bias-$k$ signed-sum coverage $[L(m,k), R(m,k)]$ for all $m \ge 0, k \le m+1$ | Standard (`propext`, `Classical.choice`, `Quot.sound`) |
| [`ConwayGuy.lean`](ConwayGuy.lean) | `ConwayGuy.band1_forbidden` | Band 1 (after Lunnon 1988, Thm. 3.9): $[1, a_1(n) - a_0(n) - 1] \subseteq D(C_{n-2})$ for all $n \ge 5$ | Standard |
| [`ConwayGuy.lean`](ConwayGuy.lean) | `ConwayGuy.band2_forbidden` | Band 2 (after Lunnon 1988, Thm. 3.9): $[a_1(n) + 1, a_0(n) + a_1(n) - 1] \subseteq D(C_{n-2})$ for all $n \ge 5$ | Standard |
| [`ConwayGuy.lean`](ConwayGuy.lean) | `ConwayGuy.tail_rigidity_dichotomy` | Sharp all-$n$ ($n \ge 5$) rigidity & twin dichotomy below $a_0(n) + a_1(n)$ | Standard |
| [`ConwayGuy.lean`](ConwayGuy.lean) | `ConwayGuy.tail_unique_non_step` | Uniqueness of $(a_0(n), a_1(n))$ whenever $p(n) \ne p(n-1)$ | Standard |
| [`ConwayGuy.lean`](ConwayGuy.lean) | `ConwayGuy.tail_twin_exists` | Existence of same-height twin at every triangular step $p(n) = p(n-1)$ | `propext`, `Quot.sound` |
| [`Lower.lean`](Lower.lean) | `Lower.unique717` | Any sum-distinct `TwoReplacements l` with $\max(l) \le 717$ satisfies `l.Perm seed` | Standard |
| [`Lower.lean`](Lower.lean) | `Lower.exclude593` | No sum-distinct `TwoReplacements l` has $\max(l) \le 593$ | Standard |
| [`Class718.lean`](Class718.lean) | `Class718.classification` | `Attains l ↔ ∃ t ∈ params, l.Perm (family t)` | Standard |
| [`Class718.lean`](Class718.lean) | `Class718.complete718` | Complete `≤ 718` characterization: `l.Perm seed ∨ ∃ t ∈ params, l.Perm (family t)` | Standard |
| [`Class718.lean`](Class718.lean) | `Class718.fifteen` | `params.length = 15 ∧ params.Nodup` | **None** |
| [`Class718.lean`](Class718.lean) | `Class718.distinctClasses` | `(family s).Perm (family t) → s = t` | `propext` |
| [`Class718.lean`](Class718.lean) | `Class718.notSeed` | `¬ (family t).Perm seed` | `propext`, `Quot.sound` |
| [`Overlap.lean`](Overlap.lean) | `Overlap.witness718` | Direct binary-splitting certificate for `t = 285` witness at `718` | `propext` |
| [`Lab.lean`](Lab.lean) | `knownGood`, `knownCollision` | Baseline positive (`[3,5,6,7]`) and negative (`[1,2,3]`) controls | **None** |
| [`research-718-scale/Scale.lean`](research-718-scale/Scale.lean) | `Resonance.forcedScale`, `fourthSlot`, `eachCoordinateNeeded` | 7-element core $K$ forces $d = 148$, exact fourth slot, coordinate minimality | `propext`, `Quot.sound` |
| [`research-718-scale/SixSlots.lean`](research-718-scale/SixSlots.lean) | `SixSlots.restored` | Any 6 elements of $K$ + multiple block + 2 free slots ($\le 718$) forces $d = 148$ | Standard |
| [`research-718-scale/Boundary.lean`](research-718-scale/Boundary.lean) | `SharpSlots.oneSlotInsufficient`, `sevenCannotForceCore` | 7 ten-element $d \ne 148$ counterexamples & overlap-7 counterexample missing `510` | `propext`, `Quot.sound` |
| [`research-718-scale/EightRetained.lean`](research-718-scale/EightRetained.lean) | `EightRetained.allPermutations`, `positive`, `relaxed`, `forced` | Complete unconditional classification of exact overlap-8 height-`718` sets (3 classes) | Standard |
| [`research-718-scale/ResidueChamber.lean`](research-718-scale/ResidueChamber.lean) | `ResidueChamber.chamber`, `sixCells`, `sevenInChamber` | Exact 3-inequality characterization of mod-148 translations (6 cells, 2 overlap-7) | `propext`, `Quot.sound` |
| [`research-718-scale/seven-proof/SevenScaleFinal.lean`](research-718-scale/seven-proof/SevenScaleFinal.lean) | `SevenProof.seven_retained_forces_scale` | Unconditional: $\max(A) = 718 \land |A \cap S_{11}| = 7 \implies \{148, 296, 592\} \subseteq A$ (287 modules) | Standard |

---

## 3. Proof Architecture of the All-$n$ Theorem

Formalizing the bias-$k$ signed-sum interval coverage of Lunnon (1988, Theorem 3.9), the core of [`ConwayGuy.lean`](ConwayGuy.lean) avoids all finite case-splitting by tracking the set $S_k(m)$ of bias-$k$ signed subset sums $\sum_{j=0}^{m} \varepsilon_j u_j$ ($\varepsilon_j \in \{-1, 0, 1\}$, $\sum \varepsilon_j = k$). We prove by induction on $m$ that for every $0 \le k \le m + 1$,
$$[L(m, k),\ R(m, k)] \subseteq S_k(m),$$
where
$$L(m, k) = 1 + \sum_{j=1}^{k+1} u_{m+j} - u_{m+k+2}, \qquad R(m, 0) = u_{m+2} - u_{m+1} - 1, \qquad R(m, k) = u_{m+2-k} - 1 + \sum_{j=m+2-k}^{m} u_j \ \ (k \ge 1).$$

- For $k = 0$, the step $m \to m + 1$ forms an **exact partition** $[L(m+1, 0), -1] \cup \{0\} \cup [1, R(m+1, 0)]$.
- For $k \ge 1$, the single overlap inequality $u_{m+1} + L(m, k-1) \le R(m, k) + 1$ telescopes to
  $$1 + \sum_{t=m+2}^{m+k+1} u_{p(t)} \le u_{m+2-k} + \sum_{j=m+2-k}^{m} u_j,$$
  which holds termwise from the two-line triangular shift identity (`cgR_shift`):
  $$r(m + k + 1) \ge k + 2 \implies r(m + 1) \ge k + 1.$$
- Specializing $k = 0$ and $k = 1$ at $m = n - 3$ yields Bands 1 and 2 on $C_{n-2}$. Combining $x \ge a_1 - a_0$, $y - x \ge a_1 - a_0$, $y \le a_1$, and $x + y \notin (a_1, a_0 + a_1)$ with the recurrence identity $3(a_1(n) - a_0(n)) - a_1(n) = u_{p(n)} - u_{p(n-1)}$ yields the sharp dichotomy immediately.

---

## 4. Scope, Limitations & Non-Claims

- **Global bounds unchanged**: Nothing in this repository alters the global bounds $526 \le f(11) \le 594$.
- **Asymptotic conjecture**: Erdős Problem #1's asymptotic conjecture ($f(n) \gg 2^n$) has already been disproved and formally verified elsewhere ([Formal Conjectures `1.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1.lean), [`tadamcz/erdos1`](https://github.com/tadamcz/erdos1)). This repository studies finite-dimensional structure and local rigidity around Conway–Guy sets.
- **Strict separation of proof tiers**: Bohman’s Theorem 1 and Results A, B, and C (`bohman-audit/*.lean`, `*.lean` and `research-718-scale/**/*.lean`) are machine-checked in Lean 4. Result D (`probe3.py` for $\max \le 717$ under 3 replacements; `seven_probe.py` for exact 2-solution completeness at overlap 7) consists of independent finite computations and is explicitly separated from Lean theorems.
- **Prior-art & novelty scope**: The bias-$k$ interval coverage and resulting double forbidden bands follow from Lunnon (1988, Theorem 3.9), and individual same-height twins at $n = 5, 8$ appear in OEIS A096858 / A276661. As documented in [`NOVELTY.md`](NOVELTY.md), our contributions are the self-contained Lean 4 formalization, the all-$n$ two-element tail-extension dichotomy with the universal `{2d, 3d} ↦ {d, 2d}` swap lemma, and the machine-checked $n = 11$ cross-chamber 15-class classification. No public overlap with these contributions was found as of 2026-12-11; this does not rule out unpublished work.
- **AI assistance disclosure**: AI coding and reasoning assistants (OpenAI Codex and Google Antigravity) assisted with exploratory Python scripts, proof structuring, Lean 4 formalization, and documentation/LaTeX editing. All main mathematical claims are independently machine-checked by the Lean 4.19.0 kernel with standard axioms only (`Audit.lean`), finite diagnostics are dual-verified by two independent algorithms (`probe3.py`), and the author reviewed all statements, attributions, and code and takes full responsibility for the work.

---

## 5. Quickstart & Reproducibility

### Prerequisites
- [elan](https://lean-lang.org/install/manual/) (automatically installs pinned `leanprover/lean4:v4.19.0` from `lean-toolchain`)
- Python 3.10+ (standard library only, zero third-party packages)

### Build & Run Full Verification Suite

```bash
# Full verification: static hygiene (all 315 .lean files) + lake build + Audit.lean + research-718-scale + Python diagnostics
python3 scripts/verify.py

# Replay the 287-module unconditional overlap-7 proof (SevenScaleFinal.lean)
cd research-718-scale/seven-proof && python3 -B verify_seven_scale.py --rebuild
```

On Windows, you can also use the batch entry point:

```bat
run.cmd all        :: full verification via scripts/verify.py
run.cmd conwayguy  :: verify all-n ConwayGuy.lean
run.cmd lower      :: verify n=11 Lower.lean
run.cmd class718   :: verify n=11 Class718.lean
run.cmd audit      :: run Audit.lean axiom check
```

---

## 6. Repository Layout

```text
.
├── bohman-audit/          # Bohman (1996), Theorem 1 for all dimensions
├── ConwayGuy.lean         # All-n (n >= 5) double forbidden-band rigidity & twin dichotomy (Lean 4)
├── Lower.lean             # n = 11 cross-chamber two-replacement lower bound <= 717 (Lean 4)
├── Class718.lean          # n = 11 exact 15-class classification at height 718 (Lean 4)
├── Overlap.lean           # Direct binary-splitting certificate for the t = 285 witness (Lean 4)
├── Lab.lean               # Core `sums` definition and axiom-free positive/negative controls (Lean 4)
├── Audit.lean             # Central `#print axioms` audit across all modules
├── research-718-scale/    # v1.1.0 formalized height-718 scale rigidity, overlap-8 & overlap-7 proofs (Lean 4)
│   ├── Scale.lean         # 7-element core K forced scale d=148 & coordinate minimality
│   ├── SixSlots.lean      # 6 elements of K + 2 free slots restore forced scale d=148
│   ├── Boundary.lean      # 7 ten-element counterexamples & overlap-7 counterexample missing 510
│   ├── EightRetained.lean # Unconditional height-718 exact overlap-8 classification (3 classes)
│   ├── ResidueChamber.lean# Exact 3-inequality mod-148 translation chamber (6 cells, 2 overlap-7)
│   ├── seven_probe.py     # Independent full 330-core overlap-7 height-718 check (2 solutions)
│   └── seven-proof/       # 287-module unconditional proof: overlap-7 height-718 => {148,296,592} ⊆ A
├── scripts/verify.py      # End-to-end static hygiene, build, axiom, and Python verification
├── probe3.py              # Dual-verified 3-replacement (165 cores) & n=5..15 double-band diagnostics
├── overlap.py             # Dual-verified 2-replacement (55 cores) finite reference script
├── search.py              # Initial local neighborhood diagnostic
├── NOVELTY.md             # Literature & repository novelty ledger
├── PROGRESS.md            # Chronological research & verification log
├── CANDIDATES.md          # Problem screening ledger
├── .github/workflows/ci.yml
├── CITATION.cff
└── LICENSE
```

---

## 7. Related Work & References

- **J. H. Conway and R. K. Guy**, *Sets of natural numbers with distinct sums*, Notices Amer. Math. Soc. **15** (1968), 345.
- **W. F. Lunnon**, *Integer sets with distinct subset-sums*, Math. Comp. **50** (1988), 297–320 ([DOI](https://doi.org/10.1090/S0025-5718-1988-0917837-5)).
- **T. Bohman**, *A sum packing problem of Erdős and the Conway–Guy sequence*, Proc. Amer. Math. Soc. **124** (1996), 3627–3636.
- **S. Costa and S. Della Fiore**, *Lower bounds for the Erdős distinct subset sums problem* ([arXiv:2609.27941](https://arxiv.org/abs/2609.27941)).
- **E. Notik**, *Positive Dual Certificates for Real Separated Subset Sums: Chamber Optimality of the Conway–Guy and Bohman Sets, and Exact Values up to Eight* ([arXiv:2611.17360](https://arxiv.org/abs/2611.17360)).
- **Google DeepMind Formal Conjectures**, [`ErdosProblems/1.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1.lean); **T. Adamczewski**, [`tadamcz/erdos1`](https://github.com/tadamcz/erdos1); **P. W. Dyson**, [`pwdyson/erdos_1`](https://github.com/pwdyson/erdos_1).
- **OEIS**: [A276661](https://oeis.org/A276661), [A096858](https://oeis.org/A096858), [A201052](https://oeis.org/A201052), [A005318](https://oeis.org/A005318); **T. Bloom**, [Erdős Problem #1](https://www.erdosproblems.com/1).
