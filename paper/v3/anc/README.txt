Earlier proof inventory for the Conway--Guy manuscript

The 457-module graph includes the fixed-tail and finite results, the
Bohman interface, entry and persistence, and certificates for indices
6 through 8. The uniform proofs have their own replay in windows/.

Run from the repository root with Lean 4.19.0 and Python 3.10+.

  lake build Mathlib.Data.Nat.Notation
  python paper/v3/anc/replay.py --repo . --inventory
  python paper/v3/anc/replay.py --repo . --jobs 2

In the extracted archive, use the bundled base/ checkout as described
in REPLAY.md. The source inventory is pinned to the supplement here
and the files from f94feb57aa9fdc6fe9a113f0dffbc4fb153dd6fa.

The --inventory option verifies hashes and graph membership only.
Options --lean and --dep-cache accept an explicit Lean executable and
an existing dependency-only .lake/packages directory, respectively.
The replay builds the project in a temporary directory.
