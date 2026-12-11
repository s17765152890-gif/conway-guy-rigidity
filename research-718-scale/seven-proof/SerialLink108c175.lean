import SerialLink96c190
import SerialCore192
import SerialCore202
import SerialCore326
import SerialCore186
import SerialCore325
import SerialCore145
import SerialCore194
import SerialCore142
import SerialCore324
import SerialCore136
import SerialCore185
import SerialCore175
namespace SevenProof.SerialLink108c175
set_option maxRecDepth 20000
set_option Elab.async false
def passed : List (List Nat) := [SerialCore192.k,SerialCore202.k,SerialCore326.k,SerialCore186.k,SerialCore325.k,SerialCore145.k,SerialCore194.k,SerialCore142.k,SerialCore324.k,SerialCore136.k,SerialCore185.k,SerialCore175.k]
theorem validated : passed.all check=true := by
  simp only [passed,List.all_cons,List.all_nil,Bool.true_and,SerialCore192.ok,SerialCore202.ok,SerialCore326.ok,SerialCore186.ok,SerialCore325.ok,SerialCore145.ok,SerialCore194.ok,SerialCore142.ok,SerialCore324.ok,SerialCore136.ok,SerialCore185.ok,SerialCore175.ok]
def remaining : List (List Nat) := [[285, 510, 550, 570, 581, 587, 590], [285, 510, 550, 570, 581, 587, 593], [285, 510, 550, 570, 581, 590, 592], [285, 510, 550, 570, 581, 590, 593], [285, 510, 550, 570, 581, 590, 594], [285, 510, 550, 570, 581, 592, 594], [285, 510, 550, 570, 587, 590, 593], [285, 510, 550, 570, 587, 590, 594], [285, 510, 550, 570, 590, 592, 594], [285, 510, 550, 570, 590, 593, 594], [285, 510, 550, 581, 587, 590, 593], [285, 510, 550, 581, 590, 592, 594], [285, 510, 550, 590, 592, 593, 594], [285, 510, 570, 581, 587, 590, 593], [285, 510, 570, 581, 587, 592, 593], [285, 510, 570, 581, 587, 593, 594], [285, 510, 570, 581, 590, 592, 594], [285, 550, 570, 581, 587, 590, 592], [285, 550, 570, 581, 587, 590, 593], [285, 550, 570, 581, 590, 592, 593], [285, 550, 570, 581, 590, 592, 594], [285, 550, 570, 581, 592, 593, 594], [285, 550, 570, 590, 592, 593, 594], [285, 570, 581, 587, 590, 592, 593], [285, 570, 581, 587, 590, 592, 594], [285, 570, 581, 587, 590, 593, 594], [285, 570, 581, 587, 592, 593, 594], [285, 570, 581, 590, 592, 593, 594], [285, 570, 587, 590, 592, 593, 594], [285, 581, 587, 590, 592, 593, 594], [433, 510, 550, 570, 587, 590, 593], [433, 510, 550, 570, 587, 590, 594], [433, 510, 550, 570, 590, 592, 594], [433, 510, 550, 581, 587, 590, 593], [433, 510, 550, 590, 592, 593, 594], [433, 510, 587, 590, 592, 593, 594], [433, 570, 587, 590, 592, 593, 594], [433, 581, 587, 590, 592, 593, 594], [510, 550, 570, 581, 587, 590, 593], [510, 550, 570, 581, 590, 592, 594], [510, 550, 570, 590, 592, 593, 594], [510, 550, 587, 590, 592, 593, 594], [510, 581, 587, 590, 592, 593, 594], [550, 570, 581, 587, 590, 592, 593], [550, 570, 587, 590, 592, 593, 594], [550, 581, 587, 590, 592, 593, 594]]
theorem eq_rest : SerialLink96c190.remaining.filter (fun k => !passed.contains k)=remaining := by decide
theorem count : remaining.length=46 := by decide
theorem completes (cert : ∀ k∈remaining, check k=true) : ∀ k∈afterPilot, check k=true := by
  apply SerialLink96c190.completes
  intro k hk
  by_cases e : k∈passed
  · exact List.all_eq_true.mp validated k e
  · apply cert
    rw [← eq_rest]
    simp [hk,e]
#print axioms completes
#print axioms count
end SevenProof.SerialLink108c175
