import SerialLink144c203
import SerialCore131
import SerialCore183
import SerialCore293
import SerialCore130
import SerialCore221
import SerialCore126
import SerialCore189
namespace SevenProof.SerialLink151c189
set_option maxRecDepth 20000
set_option Elab.async false
def passed : List (List Nat) := [SerialCore131.k,SerialCore183.k,SerialCore293.k,SerialCore130.k,SerialCore221.k,SerialCore126.k,SerialCore189.k]
theorem validated : passed.all check=true := by
  simp only [passed,List.all_cons,List.all_nil,Bool.true_and,SerialCore131.ok,SerialCore183.ok,SerialCore293.ok,SerialCore130.ok,SerialCore221.ok,SerialCore126.ok,SerialCore189.ok]
def remaining : List (List Nat) := [[285, 510, 550, 570, 587, 590, 593], [285, 581, 587, 590, 592, 593, 594], [510, 550, 587, 590, 592, 593, 594]]
theorem eq_rest : SerialLink144c203.remaining.filter (fun k => !passed.contains k)=remaining := by decide
theorem count : remaining.length=3 := by decide
theorem completes (cert : ∀ k∈remaining, check k=true) : ∀ k∈afterPilot, check k=true := by
  apply SerialLink144c203.completes
  intro k hk
  by_cases e : k∈passed
  · exact List.all_eq_true.mp validated k e
  · apply cert
    rw [← eq_rest]
    simp [hk,e]
#print axioms completes
#print axioms count
end SevenProof.SerialLink151c189
