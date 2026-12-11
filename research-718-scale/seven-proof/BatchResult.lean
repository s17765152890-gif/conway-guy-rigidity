import HeavyResult
import Core239
import Core238
import Core261
import Core283
namespace SevenProof
set_option maxRecDepth 10000
def batch : List (List Nat) := [Core239.k,Core238.k,Core261.k,Core283.k]
def outstanding := afterHeavy.filter (fun k => !batch.contains k)
theorem batch_pass : batch.all check=true := by
  simp only [batch,List.all_cons,List.all_nil,Core239.ok,Core238.ok,Core261.ok,Core283.ok,Bool.true_and]
theorem outstanding_count : outstanding.length=155 := by decide
theorem forced_of_outstanding (cert : ∀ k∈outstanding, check k=true)
    {l : List Nat} (nd : l.Nodup) (len : l.length=11) (hm : 718∈l)
    (pos : ∀ z∈l, 0<z) (cap : ∀ z∈l, z≤718)
    (overlap : (Lower.seed.filter l.contains).length=7) (ds : (sums l).Nodup) :
    148∈l ∧ 296∈l ∧ 592∈l := by
  apply forced_afterHeavy _ nd len hm pos cap overlap ds
  intro k hk
  by_cases hb : k∈batch
  · exact List.all_eq_true.mp batch_pass k hb
  · apply cert
    simp [outstanding,hk,hb]
#print axioms outstanding_count
#print axioms forced_of_outstanding
end SevenProof
