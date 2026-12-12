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

## Persistent collisions for the whole family

[Persistence.lean](local-minimum/Persistence.lean) proves `JungPersistence.persistent_collision`. Write N(1) = 20 and N(m) = K(m+1)+4 for m ≥ 2. For every m ≥ 1 and n ≥ N(m), the list obtained by omitting indices 0 and 2 and inserting the two offset entries has repeated subset sums. The theorem gives an upper bound on the valid range. Earlier dimensions require a separate analysis.

The construction and persistence law are due to Jung (§3). The Lean proof uses a different induction to initialize the witnesses.

1. Use coefficient +1 for B and −1 for A. At dimension n the pivot is p(n) = cgP(n+1). Its coefficient is 1 at an ordinary step and 0 at a jump. All later coefficients up to n−1 are 1.
2. Subtract 1 at the pivot and append 1 at n. The coefficient sum stays 1. The change in the signed gap is 2u[n] − u[p(n)] − u[n+1] = 0. The pointer lemma rules out consecutive jumps in the range used here.
3. Start with Jung’s dimension-20 witness. To pass from m to m+1 put k = K(m+1), r = K(m+2). Propagate the old witness to r+2. The next two ordinary pivots k+1 and k+2 leave two zero coefficients. At r+4 put −1 and +1 in those slots. The bias stays fixed and the gap increases by u[k+2] − u[k+1] = 2(u[k] − u[K(m)]). This is exactly the increment from offset m to m+1. Both slots precede the new pivot k+3.
4. The lemma `realize` produces actual subset sums of the retained row. Translating by the inserted entries yields a collision.

The induction starts from one explicit witness. It avoids separately evaluating a block sum for each starting dimension.
