import SerialLink120c328
import SerialCore321
import SerialCore244
import SerialCore292
import SerialCore188
import SerialCore231
import SerialCore166
import SerialCore308
import SerialCore168
import SerialCore301
import SerialCore138
import SerialCore147
import SerialCore132
namespace SevenProof.SerialLink132c132
set_option maxRecDepth 20000
set_option Elab.async false
def passed : List (List Nat) := [SerialCore321.k,SerialCore244.k,SerialCore292.k,SerialCore188.k,SerialCore231.k,SerialCore166.k,SerialCore308.k,SerialCore168.k,SerialCore301.k,SerialCore138.k,SerialCore147.k,SerialCore132.k]
theorem validated : passed.all check=true := by
  simp only [passed,List.all_cons,List.all_nil,Bool.true_and,SerialCore321.ok,SerialCore244.ok,SerialCore292.ok,SerialCore188.ok,SerialCore231.ok,SerialCore166.ok,SerialCore308.ok,SerialCore168.ok,SerialCore301.ok,SerialCore138.ok,SerialCore147.ok,SerialCore132.ok]
def remaining : List (List Nat) := [[285, 510, 550, 570, 581, 587, 590], [285, 510, 550, 570, 581, 587, 593], [285, 510, 550, 570, 581, 590, 592], [285, 510, 550, 570, 581, 590, 593], [285, 510, 550, 570, 581, 592, 594], [285, 510, 550, 570, 587, 590, 593], [285, 510, 550, 570, 590, 592, 594], [285, 510, 570, 581, 587, 590, 593], [285, 510, 570, 581, 587, 592, 593], [285, 550, 570, 581, 587, 590, 593], [285, 550, 570, 581, 590, 592, 594], [285, 570, 581, 587, 590, 592, 593], [285, 570, 581, 587, 590, 592, 594], [285, 570, 581, 587, 590, 593, 594], [285, 570, 581, 587, 592, 593, 594], [285, 570, 581, 590, 592, 593, 594], [285, 570, 587, 590, 592, 593, 594], [285, 581, 587, 590, 592, 593, 594], [433, 510, 550, 570, 587, 590, 593], [433, 581, 587, 590, 592, 593, 594], [510, 550, 570, 581, 587, 590, 593], [510, 550, 587, 590, 592, 593, 594]]
theorem eq_rest : SerialLink120c328.remaining.filter (fun k => !passed.contains k)=remaining := by decide
theorem count : remaining.length=22 := by decide
theorem completes (cert : ∀ k∈remaining, check k=true) : ∀ k∈afterPilot, check k=true := by
  apply SerialLink120c328.completes
  intro k hk
  by_cases e : k∈passed
  · exact List.all_eq_true.mp validated k e
  · apply cert
    rw [← eq_rest]
    simp [hk,e]
#print axioms completes
#print axioms count
end SevenProof.SerialLink132c132
