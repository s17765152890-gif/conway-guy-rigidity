import PilotResult
import SerialCore133
import SerialCore135
import SerialCore139
import SerialCore140
import SerialCore141
import SerialCore146
import SerialCore148
import SerialCore149
import SerialCore150
import SerialCore151
import SerialCore152
import SerialCore154
import SerialCore155
import SerialCore157
import SerialCore159
import SerialCore177
import SerialCore178
import SerialCore180
import SerialCore198
import SerialCore199
import SerialCore200
import SerialCore201
import SerialCore223
import SerialCore224
import SerialCore225
import SerialCore226
import SerialCore229
import SerialCore232
import SerialCore235
import SerialCore255
import SerialCore256
import SerialCore257
import SerialCore258
import SerialCore259
import SerialCore264
import SerialCore277
import SerialCore279
import SerialCore296
import SerialCore297
import SerialCore298
import SerialCore299
import SerialCore302
import SerialCore303
import SerialCore307
import SerialCore309
import SerialCore310
import SerialCore312
import SerialCore316
namespace SevenProof.SerialSaved48
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
def passed : List (List Nat) := [SerialCore133.k,SerialCore135.k,SerialCore139.k,SerialCore140.k,SerialCore141.k,SerialCore146.k,SerialCore148.k,SerialCore149.k,SerialCore150.k,SerialCore151.k,SerialCore152.k,SerialCore154.k,SerialCore155.k,SerialCore157.k,SerialCore159.k,SerialCore177.k,SerialCore178.k,SerialCore180.k,SerialCore198.k,SerialCore199.k,SerialCore200.k,SerialCore201.k,SerialCore223.k,SerialCore224.k,SerialCore225.k,SerialCore226.k,SerialCore229.k,SerialCore232.k,SerialCore235.k,SerialCore255.k,SerialCore256.k,SerialCore257.k,SerialCore258.k,SerialCore259.k,SerialCore264.k,SerialCore277.k,SerialCore279.k,SerialCore296.k,SerialCore297.k,SerialCore298.k,SerialCore299.k,SerialCore302.k,SerialCore303.k,SerialCore307.k,SerialCore309.k,SerialCore310.k,SerialCore312.k,SerialCore316.k]
theorem validated : passed.all check=true := by
  simp only [passed,List.all_cons,List.all_nil,Bool.true_and,SerialCore133.ok,SerialCore135.ok,SerialCore139.ok,SerialCore140.ok,SerialCore141.ok,SerialCore146.ok,SerialCore148.ok,SerialCore149.ok,SerialCore150.ok,SerialCore151.ok,SerialCore152.ok,SerialCore154.ok,SerialCore155.ok,SerialCore157.ok,SerialCore159.ok,SerialCore177.ok,SerialCore178.ok,SerialCore180.ok,SerialCore198.ok,SerialCore199.ok,SerialCore200.ok,SerialCore201.ok,SerialCore223.ok,SerialCore224.ok,SerialCore225.ok,SerialCore226.ok,SerialCore229.ok,SerialCore232.ok,SerialCore235.ok,SerialCore255.ok,SerialCore256.ok,SerialCore257.ok,SerialCore258.ok,SerialCore259.ok,SerialCore264.ok,SerialCore277.ok,SerialCore279.ok,SerialCore296.ok,SerialCore297.ok,SerialCore298.ok,SerialCore299.ok,SerialCore302.ok,SerialCore303.ok,SerialCore307.ok,SerialCore309.ok,SerialCore310.ok,SerialCore312.ok,SerialCore316.ok]
def remaining := afterPilot.filter (fun k => !passed.contains k)
theorem count : remaining.length=106 := by decide
theorem completes (cert : ∀ k∈remaining, check k=true) : ∀ k∈afterPilot, check k=true := by
  intro k hk
  by_cases e : k∈passed
  · exact List.all_eq_true.mp validated k e
  · apply cert
    simp [remaining,hk,e]
#print axioms completes
#print axioms count
end SevenProof.SerialSaved48
