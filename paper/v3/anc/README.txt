Lean supplement for the revised Conway--Guy manuscript
Python 3.10+ and Lean 4.19.0 are required.

Clone https://github.com/s17765152890-gif/conway-guy-rigidity and run from its root:
  git checkout --detach f94feb57aa9fdc6fe9a113f0dffbc4fb153dd6fa
  lake exe cache get Mathlib/Data/Nat/Notation.lean
  python /absolute/path/to/anc/replay.py --jobs 2

Use --inventory for source hashes and graph only, not a proof check.
The optional --lean and --dep-cache point to an explicit Lean executable
and existing dependency-only .lake/packages cache. The script never uses
precompiled project modules and does not modify the checkout.
The manuscript's old audit and offsets 6--8 use 457 proof modules.
For historical attribution and the limits of the claims see main.tex.
