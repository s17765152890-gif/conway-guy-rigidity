import SerialLink72c195
import SerialCore242
import SerialCore263
import SerialCore173
import SerialCore228
import SerialCore315
import SerialCore167
import SerialCore127
import SerialCore220
import SerialCore163
import SerialCore305
import SerialCore313
import SerialCore193
namespace SevenProof.SerialLink84c193
set_option maxRecDepth 20000
set_option Elab.async false
def passed : List (List Nat) := [SerialCore242.k,SerialCore263.k,SerialCore173.k,SerialCore228.k,SerialCore315.k,SerialCore167.k,SerialCore127.k,SerialCore220.k,SerialCore163.k,SerialCore305.k,SerialCore313.k,SerialCore193.k]
theorem validated : passed.all check=true := by
  simp only [passed,List.all_cons,List.all_nil,Bool.true_and,SerialCore242.ok,SerialCore263.ok,SerialCore173.ok,SerialCore228.ok,SerialCore315.ok,SerialCore167.ok,SerialCore127.ok,SerialCore220.ok,SerialCore163.ok,SerialCore305.ok,SerialCore313.ok,SerialCore193.ok]
def remaining : List (List Nat) := [[285, 510, 550, 570, 581, 587, 590], [285, 510, 550, 570, 581, 587, 593], [285, 510, 550, 570, 581, 587, 594], [285, 510, 550, 570, 581, 590, 592], [285, 510, 550, 570, 581, 590, 593], [285, 510, 550, 570, 581, 590, 594], [285, 510, 550, 570, 581, 592, 594], [285, 510, 550, 570, 587, 590, 592], [285, 510, 550, 570, 587, 590, 593], [285, 510, 550, 570, 587, 590, 594], [285, 510, 550, 570, 590, 592, 593], [285, 510, 550, 570, 590, 592, 594], [285, 510, 550, 570, 590, 593, 594], [285, 510, 550, 570, 592, 593, 594], [285, 510, 550, 581, 587, 590, 593], [285, 510, 550, 581, 590, 592, 594], [285, 510, 550, 590, 592, 593, 594], [285, 510, 570, 581, 587, 590, 592], [285, 510, 570, 581, 587, 590, 593], [285, 510, 570, 581, 587, 592, 593], [285, 510, 570, 581, 587, 592, 594], [285, 510, 570, 581, 587, 593, 594], [285, 510, 570, 581, 590, 592, 594], [285, 510, 570, 581, 592, 593, 594], [285, 510, 570, 590, 592, 593, 594], [285, 510, 587, 590, 592, 593, 594], [285, 550, 570, 581, 587, 590, 592], [285, 550, 570, 581, 587, 590, 593], [285, 550, 570, 581, 587, 590, 594], [285, 550, 570, 581, 587, 592, 593], [285, 550, 570, 581, 587, 592, 594], [285, 550, 570, 581, 587, 593, 594], [285, 550, 570, 581, 590, 592, 593], [285, 550, 570, 581, 590, 592, 594], [285, 550, 570, 581, 590, 593, 594], [285, 550, 570, 581, 592, 593, 594], [285, 550, 570, 587, 590, 592, 593], [285, 550, 570, 587, 590, 593, 594], [285, 550, 570, 590, 592, 593, 594], [285, 550, 587, 590, 592, 593, 594], [285, 570, 581, 587, 590, 592, 593], [285, 570, 581, 587, 590, 592, 594], [285, 570, 581, 587, 590, 593, 594], [285, 570, 581, 587, 592, 593, 594], [285, 570, 581, 590, 592, 593, 594], [285, 570, 587, 590, 592, 593, 594], [285, 581, 587, 590, 592, 593, 594], [433, 510, 550, 570, 587, 590, 593], [433, 510, 550, 570, 587, 590, 594], [433, 510, 550, 570, 590, 592, 594], [433, 510, 550, 581, 587, 590, 593], [433, 510, 550, 587, 590, 592, 594], [433, 510, 550, 590, 592, 593, 594], [433, 510, 587, 590, 592, 593, 594], [433, 550, 587, 590, 592, 593, 594], [433, 570, 587, 590, 592, 593, 594], [433, 581, 587, 590, 592, 593, 594], [510, 550, 570, 581, 587, 590, 593], [510, 550, 570, 581, 590, 592, 594], [510, 550, 570, 590, 592, 593, 594], [510, 550, 587, 590, 592, 593, 594], [510, 570, 587, 590, 592, 593, 594], [510, 581, 587, 590, 592, 593, 594], [550, 570, 581, 587, 590, 592, 593], [550, 570, 581, 587, 590, 592, 594], [550, 570, 581, 587, 590, 593, 594], [550, 570, 581, 587, 592, 593, 594], [550, 570, 581, 590, 592, 593, 594], [550, 570, 587, 590, 592, 593, 594], [550, 581, 587, 590, 592, 593, 594]]
theorem eq_rest : SerialLink72c195.remaining.filter (fun k => !passed.contains k)=remaining := by decide
theorem count : remaining.length=70 := by decide
theorem completes (cert : ∀ k∈remaining, check k=true) : ∀ k∈afterPilot, check k=true := by
  apply SerialLink72c195.completes
  intro k hk
  by_cases e : k∈passed
  · exact List.all_eq_true.mp validated k e
  · apply cert
    rw [← eq_rest]
    simp [hk,e]
#print axioms completes
#print axioms count
end SevenProof.SerialLink84c193
