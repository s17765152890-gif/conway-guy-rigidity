import Lab
import Overlap
import Lower
import Class718
import ConwayGuy
import Theorem1

/-!
# Central Axiom Audit

Importing all library modules and printing the exact axiom footprint of every main theorem.
Run via `lake env lean Audit.lean` or `python scripts/verify.py`.
-/

-- Baseline controls
#print axioms knownGood
#print axioms knownCollision

-- n = 11 witness certificate
#print axioms Overlap.witness718

-- n = 11 cross-chamber two-replacement lower bound
#print axioms Lower.core717
#print axioms Lower.unique717
#print axioms Lower.exclude593

-- n = 11 exact 15-class classification at height 718
#print axioms Class718.classification
#print axioms Class718.complete718
#print axioms Class718.realized
#print axioms Class718.fifteen
#print axioms Class718.distinctClasses
#print axioms Class718.notSeed

-- All-n (n >= 5) structural theorems (zero enumeration)
#print axioms ConwayGuy.swap_3d_to_d
#print axioms ConwayGuy.cg_coverage
#print axioms ConwayGuy.band1_forbidden
#print axioms ConwayGuy.band2_forbidden
#print axioms ConwayGuy.tail_rigidity_dichotomy
#print axioms ConwayGuy.tail_unique_non_step
#print axioms ConwayGuy.tail_twin_exists
#print axioms ConwayGuy.cg_n11_params
#print axioms ConwayGuy.cg_n12_step

-- Bohman (1996), Theorem 1 and the row order used by tail_twin_exists
#print axioms BohmanElim.claim1
#print axioms BohmanElim.claim2_list
#print axioms BohmanElim.claim3
#print axioms BohmanElim.smooth_kernel
#print axioms BohmanAudit.theorem1
#print axioms BohmanAudit.full_row
