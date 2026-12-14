# Conway–Guy offset windows

This directory replays the proofs for Henry Chan Jung's [two-replacement family](https://doi.org/10.5281/zenodo.25101201). The 140 proof modules include the local dependencies in `Inputs/`. The additional module `LumenSelector.lean` imports the window theorem and contributes three separate axiom queries.

## Replay

Use Python 3.9+ (standard library) and Lean 4.19.0. From the repository root, run

```sh
python paper/v3/windows/replay.py --inventory
lake build Mathlib.Data.Nat.Notation
python paper/v3/windows/replay.py --repo . --build windows-build
```

The inventory checks the source layout, imports and query counts without invoking Lean. Skip the Lake step if the pinned dependencies are already built. For a separate copy, run `python replay.py --repo /path/to/checkout` with a checkout containing the prepared `.lake/packages`. Use `--lean` to specify the Lean executable if needed.

The replay builds each module in import order with `lean -j1`, using only the fresh output directory and the dependency libraries. It matches every printed declaration to its query and permits only `propext`, `Classical.choice` and `Quot.sound`. Expect **572 reports plus 3 for the selector**. An empty or new `--build` directory keeps the compiled modules, `axioms.txt` and `GapRows.txt`. Omit the option for a temporary build.

`ExportRows.lean` emits 7,042 signed words at the first collision for `m = 1,…,8`. The Python check independently generates the words and compares them as sets, checking uniqueness, pinned positions, signed sums, weights and pair counts. This finite check complements the general Lean proofs.

## Proof entry points

- [GapExact.lean](GapExact.lean) gives both exact windows in `CGGap.windows`.
- [GapPairLaw.lean](GapPairLaw.lean) counts unordered colliding subset pairs at the first collision. [GapSharpClasses.lean](GapSharpClasses.lean) characterizes the possible sizes and intersections.
- [LumenSelector.lean](LumenSelector.lean) selects the least valid family index for every dimension at least 13 and proves its height is minimal among valid offsets in this family.
