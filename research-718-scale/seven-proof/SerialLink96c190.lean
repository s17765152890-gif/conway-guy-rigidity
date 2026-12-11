import SerialLink84c193
import SerialCore241
import SerialCore320
import SerialCore129
import SerialCore184
import SerialCore165
import SerialCore181
import SerialCore187
import SerialCore161
import SerialCore286
import SerialCore170
import SerialCore323
import SerialCore190
namespace SevenProof.SerialLink96c190
set_option maxRecDepth 20000
set_option Elab.async false
def passed : List (List Nat) := [SerialCore241.k,SerialCore320.k,SerialCore129.k,SerialCore184.k,SerialCore165.k,SerialCore181.k,SerialCore187.k,SerialCore161.k,SerialCore286.k,SerialCore170.k,SerialCore323.k,SerialCore190.k]
theorem validated : passed.all check=true := by
  simp only [passed,List.all_cons,List.all_nil,Bool.true_and,SerialCore241.ok,SerialCore320.ok,SerialCore129.ok,SerialCore184.ok,SerialCore165.ok,SerialCore181.ok,SerialCore187.ok,SerialCore161.ok,SerialCore286.ok,SerialCore170.ok,SerialCore323.ok,SerialCore190.ok]
def remaining : List (List Nat) := [[285, 510, 550, 570, 581, 587, 590], [285, 510, 550, 570, 581, 587, 593], [285, 510, 550, 570, 581, 590, 592], [285, 510, 550, 570, 581, 590, 593], [285, 510, 550, 570, 581, 590, 594], [285, 510, 550, 570, 581, 592, 594], [285, 510, 550, 570, 587, 590, 592], [285, 510, 550, 570, 587, 590, 593], [285, 510, 550, 570, 587, 590, 594], [285, 510, 550, 570, 590, 592, 593], [285, 510, 550, 570, 590, 592, 594], [285, 510, 550, 570, 590, 593, 594], [285, 510, 550, 570, 592, 593, 594], [285, 510, 550, 581, 587, 590, 593], [285, 510, 550, 581, 590, 592, 594], [285, 510, 550, 590, 592, 593, 594], [285, 510, 570, 581, 587, 590, 593], [285, 510, 570, 581, 587, 592, 593], [285, 510, 570, 581, 587, 593, 594], [285, 510, 570, 581, 590, 592, 594], [285, 510, 570, 590, 592, 593, 594], [285, 550, 570, 581, 587, 590, 592], [285, 550, 570, 581, 587, 590, 593], [285, 550, 570, 581, 587, 592, 593], [285, 550, 570, 581, 587, 592, 594], [285, 550, 570, 581, 590, 592, 593], [285, 550, 570, 581, 590, 592, 594], [285, 550, 570, 581, 592, 593, 594], [285, 550, 570, 587, 590, 592, 593], [285, 550, 570, 587, 590, 593, 594], [285, 550, 570, 590, 592, 593, 594], [285, 550, 587, 590, 592, 593, 594], [285, 570, 581, 587, 590, 592, 593], [285, 570, 581, 587, 590, 592, 594], [285, 570, 581, 587, 590, 593, 594], [285, 570, 581, 587, 592, 593, 594], [285, 570, 581, 590, 592, 593, 594], [285, 570, 587, 590, 592, 593, 594], [285, 581, 587, 590, 592, 593, 594], [433, 510, 550, 570, 587, 590, 593], [433, 510, 550, 570, 587, 590, 594], [433, 510, 550, 570, 590, 592, 594], [433, 510, 550, 581, 587, 590, 593], [433, 510, 550, 590, 592, 593, 594], [433, 510, 587, 590, 592, 593, 594], [433, 570, 587, 590, 592, 593, 594], [433, 581, 587, 590, 592, 593, 594], [510, 550, 570, 581, 587, 590, 593], [510, 550, 570, 581, 590, 592, 594], [510, 550, 570, 590, 592, 593, 594], [510, 550, 587, 590, 592, 593, 594], [510, 581, 587, 590, 592, 593, 594], [550, 570, 581, 587, 590, 592, 593], [550, 570, 581, 587, 590, 593, 594], [550, 570, 581, 587, 592, 593, 594], [550, 570, 581, 590, 592, 593, 594], [550, 570, 587, 590, 592, 593, 594], [550, 581, 587, 590, 592, 593, 594]]
theorem eq_rest : SerialLink84c193.remaining.filter (fun k => !passed.contains k)=remaining := by decide
theorem count : remaining.length=58 := by decide
theorem completes (cert : ∀ k∈remaining, check k=true) : ∀ k∈afterPilot, check k=true := by
  apply SerialLink84c193.completes
  intro k hk
  by_cases e : k∈passed
  · exact List.all_eq_true.mp validated k e
  · apply cert
    rw [← eq_rest]
    simp [hk,e]
#print axioms completes
#print axioms count
end SevenProof.SerialLink96c190
