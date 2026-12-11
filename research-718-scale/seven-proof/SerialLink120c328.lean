import SerialLink108c175
import SerialCore322
import SerialCore327
import SerialCore265
import SerialCore196
import SerialCore222
import SerialCore144
import SerialCore160
import SerialCore191
import SerialCore182
import SerialCore153
import SerialCore227
import SerialCore328
namespace SevenProof.SerialLink120c328
set_option maxRecDepth 20000
set_option Elab.async false
def passed : List (List Nat) := [SerialCore322.k,SerialCore327.k,SerialCore265.k,SerialCore196.k,SerialCore222.k,SerialCore144.k,SerialCore160.k,SerialCore191.k,SerialCore182.k,SerialCore153.k,SerialCore227.k,SerialCore328.k]
theorem validated : passed.all check=true := by
  simp only [passed,List.all_cons,List.all_nil,Bool.true_and,SerialCore322.ok,SerialCore327.ok,SerialCore265.ok,SerialCore196.ok,SerialCore222.ok,SerialCore144.ok,SerialCore160.ok,SerialCore191.ok,SerialCore182.ok,SerialCore153.ok,SerialCore227.ok,SerialCore328.ok]
def remaining : List (List Nat) := [[285, 510, 550, 570, 581, 587, 590], [285, 510, 550, 570, 581, 587, 593], [285, 510, 550, 570, 581, 590, 592], [285, 510, 550, 570, 581, 590, 593], [285, 510, 550, 570, 581, 590, 594], [285, 510, 550, 570, 581, 592, 594], [285, 510, 550, 570, 587, 590, 593], [285, 510, 550, 570, 587, 590, 594], [285, 510, 550, 570, 590, 592, 594], [285, 510, 550, 581, 587, 590, 593], [285, 510, 570, 581, 587, 590, 593], [285, 510, 570, 581, 587, 592, 593], [285, 510, 570, 581, 587, 593, 594], [285, 510, 570, 581, 590, 592, 594], [285, 550, 570, 581, 587, 590, 593], [285, 550, 570, 581, 590, 592, 593], [285, 550, 570, 581, 590, 592, 594], [285, 570, 581, 587, 590, 592, 593], [285, 570, 581, 587, 590, 592, 594], [285, 570, 581, 587, 590, 593, 594], [285, 570, 581, 587, 592, 593, 594], [285, 570, 581, 590, 592, 593, 594], [285, 570, 587, 590, 592, 593, 594], [285, 581, 587, 590, 592, 593, 594], [433, 510, 550, 570, 587, 590, 593], [433, 510, 550, 581, 587, 590, 593], [433, 510, 550, 590, 592, 593, 594], [433, 570, 587, 590, 592, 593, 594], [433, 581, 587, 590, 592, 593, 594], [510, 550, 570, 581, 587, 590, 593], [510, 550, 570, 581, 590, 592, 594], [510, 550, 570, 590, 592, 593, 594], [510, 550, 587, 590, 592, 593, 594], [510, 581, 587, 590, 592, 593, 594]]
theorem eq_rest : SerialLink108c175.remaining.filter (fun k => !passed.contains k)=remaining := by decide
theorem count : remaining.length=34 := by decide
theorem completes (cert : ∀ k∈remaining, check k=true) : ∀ k∈afterPilot, check k=true := by
  apply SerialLink108c175.completes
  intro k hk
  by_cases e : k∈passed
  · exact List.all_eq_true.mp validated k e
  · apply cert
    rw [← eq_rest]
    simp [hk,e]
#print axioms completes
#print axioms count
end SevenProof.SerialLink120c328
