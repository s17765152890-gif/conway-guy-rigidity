# Two-element replacements in Conway–Guy sets

**Exact windows, first collisions and local rigidity** · Le Shen · V3 · 14 December 2026

[Read the paper (PDF)](Conway-Guy-revised.pdf) · [LaTeX](main.tex) · [Download all proof sources and LaTeX](Conway-Guy-revised-source.tar.gz) · [SHA-256](SHA256SUMS.txt)

[Henry Chan Jung](https://doi.org/10.5281/zenodo.25101201) changed the largest and third-largest seed entries while preserving their sum. He gave the construction, the minimum at dimension 13 under at most two changes, the first five computed ranges, the height-entry law, and the persistent collisions with their starting witness. The paper proves the exact ranges for **every** offset in this family and counts all equal-sum pairs at the first collision.

## Results

For index $m\ge1$ put $K_m=\binom{m+4}{2}$, $N_1=20$, and $N_m=K_{m+1}+4$ for $m\ge2$.

| Question | Answer | Formal statement |
| --- | --- | --- |
| When is the replacement positive and sum-distinct? | $K_m\le n<N_m$ | [`CGGap.windows`](windows/GapExact.lean) |
| When is it also below the sum of the two smallest seed entries? | $K_m+3\le n<N_m$ | [`CGGap.windows`](windows/GapExact.lean) |
| Which dimensions admit such a row? | Every $n\ge13$, with exactly two changes and the same total | [`all_dimensions`](windows/GapResult.lean) |
| Which row has least height among these offsets? | The first positive index with $n<N_m$ | [`selectOffset_opt`](windows/LumenSelector.lean) |
| How many pairs collide at $N_m$? | Theorem 4.1 counts unordered pairs and repeated values. Each repeated sum occurs twice. | [`first_statistics`](windows/GapFamilyCounts.lean) |
| Which subset sizes and intersections occur? | Theorem 4.1 gives each class and its multiplicity. | [`class_profile`](windows/GapStrata.lean) and [`class_iff`](windows/GapSharpClasses.lean) |

The replacement maximum exceeds the seed maximum $u_n$. The minimum in Corollary 1.2 compares valid offsets within Jung's family. The selector uses `Classical.choose` and is noncomputable.

Section 3 explains how a one-sided step condition survives descent through triangular blocks. Section 4 counts the remaining signed words by reflection of lattice paths and then restores common subset elements. At $m=2$, the three disjoint pairs give $4+1+4=9$ unordered pairs including intersections.

## Reproduction

Follow [REPLAY.md](REPLAY.md) for separate commands from a checkout or the self-contained project sources in the archive. Both routes require Lean 4.19.0 and the pinned external dependencies. The root CI does not run these two scripts.

- [New replay](windows/README.md) — 140 proof modules and 572 axiom reports. The optional mathematical corollary in `LumenSelector.lean` adds one module and three reports, included by the script. A separate exporter supplies 7,042 signed words for comparison with Python.
- [Earlier replay](anc/README.txt) — 457 modules for the original results, the Bohman interface, the finite classifications, entry and persistence, and the individual certificates for indices 6–8. The two import graphs overlap.

## Version history

The [original preprint](https://arxiv.org/abs/2612.17291v1) and [earlier PDF](../main.pdf) remain available. V3 here denotes the repository manuscript. The V2 author draft of 12 December has source SHA-256 `cb76b51307e93f3a7f9d66935d95cb39ea39c0ef32a4d1e37538cdde272412fd`.

| Result | V2 theorem | This manuscript |
| --- | --- | --- |
| Swap and fixed-tail dichotomy | 1.1, 1.3 | 5.1, 5.3 |
| Signed interval coverage | 2.4 | 5.7 |
| Fifteen non-seed classes at height 718 with at least nine retained | 1.5 | 6.2 |
| Exactly seven retained at height 718 | 5.1 | 6.6 |
| Jung's local minimum 2567 at dimension 13 | 5.2 | 6.7 |

The previous V3 snapshot gave separate post-entry proofs for indices 6–8. Retrieve it from the repository root without changing the working tree.

```sh
git archive --format=zip --output=previous-v3.zip a1a23143b5579fa08a6a31bf26bc47fdf33f1b70 paper/v3
```
