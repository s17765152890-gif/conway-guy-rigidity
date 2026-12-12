# Two replacements in Conway–Guy rows

This directory formalizes results of **Henry Chan Jung**, [Two Changes to Conway–Guy Sets Below Shen’s Bound](https://doi.org/10.5281/zenodo.25101201), concerning [Shen, §5(1)](https://arxiv.org/abs/2612.17291v1). The construction, original extremal search and offset laws are Jung’s. This repository supplies Lean proofs.

Run from the repository root with elan, Lean 4.19.0 and Python 3.10+.

~~~sh
python -B fixed-total-audit/verify.py
~~~

The verifier compiles the checked-in certificates in a fresh directory and checks the printed axioms. It requires no search or certificate generation.

* [FixedTotal.lean](FixedTotal.lean) proves the three-test criterion under equal pair totals and checks the witness replacing 2282 and 2284 by 1999 and 2567.
* [Minimum.lean](local-minimum/Minimum.lean) proves `JungMinimum.minimum2567` for every non-seed 13-element sum-distinct set of positive integers retaining at least eleven seed entries. [BoundCore](local-minimum/BoundCore.lean) uses all four tests, including the pair sum. [BoundTable](local-minimum/BoundTable.lean) covers all 78 retained cores. The unrestricted minimum is a separate question.
* [Entry.lean](local-minimum/Entry.lean) proves `JungEntry.entry_iff` for every m ≥ 1 and n ≥ 3. With K(m) = (m+3)(m+4)/2 and offset u[K(m)] − 24, the new height is below the sum of the two smallest original entries exactly when n ≥ K(m)+3.

[中文证明说明](local-minimum/README.md)
