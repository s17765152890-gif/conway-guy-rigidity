import PilotResult
import SerialCore149
import SerialCore150
import SerialCore151
import SerialCore152
import SerialCore154
import SerialCore155
import SerialCore159
import SerialCore177
import SerialCore180
import SerialCore198
import SerialCore223
import SerialCore224
import SerialCore225
import SerialCore229
import SerialCore235
import SerialCore256
import SerialCore257
import SerialCore264
import SerialCore277
import SerialCore279
import SerialCore297
import SerialCore299
import SerialCore307
import SerialCore312
namespace SevenProof.SerialSaved24
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
def passed : List (List Nat) := [SerialCore149.k,SerialCore150.k,SerialCore151.k,SerialCore152.k,SerialCore154.k,SerialCore155.k,SerialCore159.k,SerialCore177.k,SerialCore180.k,SerialCore198.k,SerialCore223.k,SerialCore224.k,SerialCore225.k,SerialCore229.k,SerialCore235.k,SerialCore256.k,SerialCore257.k,SerialCore264.k,SerialCore277.k,SerialCore279.k,SerialCore297.k,SerialCore299.k,SerialCore307.k,SerialCore312.k]
theorem validated : passed.all check=true := by
  simp only [passed,List.all_cons,List.all_nil,Bool.true_and,SerialCore149.ok,SerialCore150.ok,SerialCore151.ok,SerialCore152.ok,SerialCore154.ok,SerialCore155.ok,SerialCore159.ok,SerialCore177.ok,SerialCore180.ok,SerialCore198.ok,SerialCore223.ok,SerialCore224.ok,SerialCore225.ok,SerialCore229.ok,SerialCore235.ok,SerialCore256.ok,SerialCore257.ok,SerialCore264.ok,SerialCore277.ok,SerialCore279.ok,SerialCore297.ok,SerialCore299.ok,SerialCore307.ok,SerialCore312.ok]
def remaining := afterPilot.filter (fun k => !passed.contains k)
theorem count : remaining.length=130 := by decide
theorem completes (cert : ∀ k∈remaining, check k=true) : ∀ k∈afterPilot, check k=true := by
  intro k hk
  by_cases e : k∈passed
  · exact List.all_eq_true.mp validated k e
  · apply cert
    simp [remaining,hk,e]
#print axioms completes
#print axioms count
end SevenProof.SerialSaved24
