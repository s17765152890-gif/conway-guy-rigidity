import SerialLink132c132
import SerialCore204
import SerialCore143
import SerialCore207
import SerialCore128
import SerialCore134
import SerialCore295
import SerialCore205
import SerialCore206
import SerialCore162
import SerialCore208
import SerialCore164
import SerialCore203
namespace SevenProof.SerialLink144c203
set_option maxRecDepth 20000
set_option Elab.async false
def passed : List (List Nat) := [SerialCore204.k,SerialCore143.k,SerialCore207.k,SerialCore128.k,SerialCore134.k,SerialCore295.k,SerialCore205.k,SerialCore206.k,SerialCore162.k,SerialCore208.k,SerialCore164.k,SerialCore203.k]
theorem validated : passed.all check=true := by
  simp only [passed,List.all_cons,List.all_nil,Bool.true_and,SerialCore204.ok,SerialCore143.ok,SerialCore207.ok,SerialCore128.ok,SerialCore134.ok,SerialCore295.ok,SerialCore205.ok,SerialCore206.ok,SerialCore162.ok,SerialCore208.ok,SerialCore164.ok,SerialCore203.ok]
def remaining : List (List Nat) := [[285, 510, 550, 570, 581, 587, 590], [285, 510, 550, 570, 581, 590, 592], [285, 510, 550, 570, 581, 590, 593], [285, 510, 550, 570, 587, 590, 593], [285, 550, 570, 581, 587, 590, 593], [285, 550, 570, 581, 590, 592, 594], [285, 581, 587, 590, 592, 593, 594], [433, 510, 550, 570, 587, 590, 593], [433, 581, 587, 590, 592, 593, 594], [510, 550, 587, 590, 592, 593, 594]]
theorem eq_rest : SerialLink132c132.remaining.filter (fun k => !passed.contains k)=remaining := by decide
theorem count : remaining.length=10 := by decide
theorem completes (cert : ∀ k∈remaining, check k=true) : ∀ k∈afterPilot, check k=true := by
  apply SerialLink132c132.completes
  intro k hk
  by_cases e : k∈passed
  · exact List.all_eq_true.mp validated k e
  · apply cert
    rw [← eq_rest]
    simp [hk,e]
#print axioms completes
#print axioms count
end SevenProof.SerialLink144c203
