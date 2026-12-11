import BatchResult
import Pilot311
import Pilot239
namespace SevenProof
set_option maxRecDepth 10000
def afterPilot := outstanding.erase Pilot311.k
theorem afterPilot_count : afterPilot.length=154 := by decide
theorem forced_afterPilot (cert : ∀ k∈afterPilot, check k=true)
    {l : List Nat} (nd : l.Nodup) (len : l.length=11) (hm : 718∈l)
    (pos : ∀ z∈l, 0<z) (cap : ∀ z∈l, z≤718)
    (overlap : (Lower.seed.filter l.contains).length=7) (ds : (sums l).Nodup) :
    148∈l ∧ 296∈l ∧ 592∈l := by
  apply forced_of_outstanding _ nd len hm pos cap overlap ds
  intro k hk
  by_cases e : k=Pilot311.k
  · exact e ▸ Pilot311.ok
  · exact cert k ((List.mem_erase_of_ne e).mpr hk)
#print axioms forced_afterPilot
#print axioms afterPilot_count
end SevenProof
