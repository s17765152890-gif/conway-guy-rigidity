# Reproducing the paper

Use Python 3.10 or newer (standard library), elan with Lean 4.19.0, and Lake. Both scripts use a fresh directory of project objects and allow prebuilt libraries for the pinned external dependencies. The base commit for the earlier proofs is `f94feb57aa9fdc6fe9a113f0dffbc4fb153dd6fa`. The mathlib revision is `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

## From a repository checkout

Start at the repository root. Skip the Lake command if the dependency has already been built.

```sh
lake build Mathlib.Data.Nat.Notation
python paper/v3/windows/replay.py --repo .
python paper/v3/anc/replay.py --repo . --jobs 2
```

To check only the inventories, run

```sh
python paper/v3/windows/replay.py --inventory
python paper/v3/anc/replay.py --repo . --inventory
```

For a byte-level check of the V3 files, run `sha256sum -c SHA256SUMS.txt` inside `paper/v3` on a fresh checkout. The manifest omits itself.

## From the source archive

Extract `Conway-Guy-revised-source.tar.gz` into an empty directory. Run the following from the directory containing `main.tex`. The bundled `base/` contains the dependency pins, the required repository sources and the finite check. It does not require a Git checkout. Lake needs access to its dependencies on the first build.

```sh
sha256sum -c SOURCE-SHA256.txt
python windows/replay.py --inventory
python anc/replay.py --repo base --inventory
cd base
lake build Mathlib.Data.Nat.Notation
cd ..
python windows/replay.py --repo base
python anc/replay.py --repo base --jobs 2
```

The inventory options check layout and imports. The earlier replay also verifies the LF-normalized hashes in `anc/sources.sha256`. Only the commands without `--inventory` run Lean. Add `--build windows-build` to the windows command to retain the compiled files, axiom reports and signed words in a new directory.

## Reading the results

- **Uniform windows and counting.** The release was checked locally on Lean 4.19.0 with a clean single-job build. All 572 axiom reports from the 140 proof modules and three from the selector passed. The reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The exporter is separate from the 141 proof modules.
- **Finite cross-check.** Python independently generated all 7,042 distinct signed words for indices 1 through 8 and matched the Lean export. The word counts were 1, 3, 11, 37, 124, 420, 1,441 and 5,005. The LF-normalized SHA-256 of the exported text is `0fbeed9dd60c01ff4b59f1c20864f896ec4902c4300c4d1999be9b164961fa5c`. The universal results are proved in Lean.
- **Earlier proofs.** The 457-module replay passed for the preceding V3 snapshot after resuming the same clean build at module 438. This revision rechecked the source hashes and import graph against that inventory. The earlier finite offset certificates remain independently reproducible.
- **Observation 6.5.** Run `python probe3.py` from the repository root or `python base/probe3.py` in the extracted archive. This is a separate finite computation.

## Typesetting

Use a TeX Live installation with pdfLaTeX, the AMS classes, Latin Modern, geometry, booktabs, needspace, enumitem, microtype, xcolor and hyperref. Run the following three times from the directory containing `main.tex`.

```sh
pdflatex -interaction=nonstopmode -halt-on-error -file-line-error main.tex
```

The output is `main.pdf`. The distributed copy is named `Conway-Guy-revised.pdf`. PDF bytes can vary across TeX installations.
