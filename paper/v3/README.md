# Conway–Guy preprint: revision 3 draft

[Reviewed PDF](Conway-Guy-revised.pdf) · [LaTeX](main.tex) · [Exact source archive](Conway-Guy-revised-source.tar.gz)

This is a repository snapshot of the revised manuscript, not an announcement of an arXiv version. The historical PDF in the parent directory is unchanged.

The revision credits Lunnon's earlier observation of the swap and separates it from the all-transition proof. For Jung's offset family the Lean certificates give the exact post-entry collision-free intervals below.

| Offset | Collision-free dimensions from entry | First collision |
| --- | --- | --- |
| 6 | 48–58 | 59 |
| 7 | 58–69 | 70 |
| 8 | 69–81 | 82 |

The statements do not cover dimensions below entry or establish an exact window for offsets 9 and above.

## Replay

Install Lean 4.19.0 via elan and Python 3.10+. From the repository root:

    lake exe cache get Mathlib/Data/Nat/Notation.lean
    python paper/v3/anc/replay.py --repo . --jobs 2

The stable base for the proof inventory is commit f94feb57aa9fdc6fe9a113f0dffbc4fb153dd6fa. See [the ancillary README](anc/README.txt) for instructions with a separate checkout of the pinned base. Add '--inventory' for a hash and dependency-graph check only.

The archive was unpacked and its 457 project proof modules rebuilt from source on Lean 4.19.0, resuming at module 438 in the same clean build directory. Only dependency caches were reused. The audited declarations use only propext, Classical.choice and Quot.sound.
