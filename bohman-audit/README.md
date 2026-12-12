# Distinct subset sums in every Conway–Guy row

For every natural number $n$, the $2^n$ subsets of the row
$S_n = (u_n-u_j)_{j=n-1,\ldots,0}$ have pairwise distinct sums. The empty row has the single subset sum zero.
This directory formalizes [Tom Bohman, Theorem 1, Proc. AMS 124 (1996), 3627–3636](https://doi.org/10.1090/S0002-9939-96-03653-2) using the triangular thresholds in [ConwayGuy.lean](../ConwayGuy.lean).

## Reproduce

Run from the repository root with elan and the pinned Lean 4.19.0 toolchain.

~~~sh
lake build Bohman
lake env lean bohman-audit/Theorem1.lean
~~~

Both declarations print only `propext`, `Classical.choice` and `Quot.sound`. The default build and [central audit](../Audit.lean) include this proof. The repository-wide command is `python3 scripts/verify.py`. The large overlap-7 certificate has its own [replay instructions](../research-718-scale/README.md).

~~~lean
import Theorem1
open ConwayGuy

#check BohmanAudit.theorem1
-- (n : Nat) → (sums (cgTailAux n n)).Nodup

#check BohmanAudit.full_row
-- {n : Nat} → 2 ≤ n → (sums (cgA1 n :: cgA0 n :: cgTail n)).Nodup
~~~

The second declaration exchanges the two smallest entries to match the hypothesis of `ConwayGuy.tail_twin_exists`.

## Proof guide

| Source | Role |
| --- | --- |
| [SuffixBridge](SuffixBridge.lean) | Converts signed subset relations into smooth integer vectors by taking prefix sums. The inverse takes adjacent differences. |
| [TailBridge](TailBridge.lean) | Connects signed relations to differences of actual subset sums. |
| [Window](Window.lean) | Locates triangular blocks and the two-index increase in the inverse window. |
| [Claim2](Claim2.lean) | Defines elimination, proves orthogonality and rules out smoothness when all remaining corrections are positive. |
| [Claim1](Claim1.lean) | Propagates positivity from the last coordinate to the start of its window. It imports the elimination definitions in Claim2. |
| [Claim3](Claim3.lean) | Handles interrupted positivity, discharges the induction hypothesis and rules out nonzero smooth vectors in the kernel. |
| [Theorem1](Theorem1.lean) | Restores the project row order and proves that the list of all subset sums has no duplicates. |

The code uses the triangular block formula for the recurrence index throughout. The identity with the nearest-integer square-root notation is explained in the [Chinese audit notes](AUDIT.md) and remains a separate formalization task.
