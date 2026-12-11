import Residual
import Top
namespace SevenProof
open Lower
set_option maxRecDepth 10000
def pending := remaining.erase sparseCore
theorem pending_count : pending.length=160 := by decide
theorem forced_of_pending (cert : ∀ k∈pending, check k=true)
    {l : List Nat} (nd : l.Nodup) (len : l.length=11) (hm : 718∈l)
    (pos : ∀ z∈l, 0<z) (cap : ∀ z∈l, z≤718)
    (overlap : (seed.filter l.contains).length=7) (ds : (sums l).Nodup) :
    148∈l ∧ 296∈l ∧ 592∈l := by
  apply forced_of_remaining _ nd len hm pos cap overlap ds
  intro k hk
  by_cases e : k=sparseCore
  · simpa [e] using sparse_checked
  · exact cert k ((List.mem_erase_of_ne e).mpr hk)
#print axioms pending_count
#print axioms forced_of_pending
end SevenProof
