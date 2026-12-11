import Scale

namespace SharpSlots
open Lower Class718 Resonance

/-- A tenth element survives even at each of the seven non-148 deletion witnesses. -/
def examples : List (Nat × Nat × Nat) :=
  [(510,16,253),(550,23,315),(587,5,288),(590,5,284),(593,5,281),(594,5,282),(718,32,256)]

theorem oneSlotInsufficient (a : Nat) (ha : a∈K) :
    ∃ d u, 0<d ∧ 4*d≤718 ∧ d≠148 ∧ 0<u ∧ u≤718 ∧
      (sums (u :: triple false d (K.erase a))).Nodup := by
  have keys : examples.map Prod.fst = K := by decide
  rw [←keys] at ha
  obtain ⟨⟨_,d,u⟩,hp,rfl⟩ := List.mem_map.mp ha
  have cert : examples.all (fun e => decide
      (0<e.2.1 ∧ 4*e.2.1≤718 ∧ e.2.1≠148 ∧ 0<e.2.2 ∧ e.2.2≤718)
      && works (e.2.2::triple false e.2.1 (K.erase e.1))) = true := by decide
  obtain ⟨h,ok⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp cert _ hp)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := of_decide_eq_true h
  exact ⟨d,u,h₁,h₂,h₃,h₄,h₅,works_sound ok⟩

def sevenOnly := [148,296,550,581,587,590,592,593,594,658,718]

theorem sevenCannotForceCore :
    sevenOnly.length = 11 ∧ (sevenOnly.filter (fun z => seed.contains z)).length = 7 ∧
      510 ∉ sevenOnly ∧ 718 ∈ sevenOnly ∧ (∀ z∈sevenOnly, z≤718) ∧ (sums sevenOnly).Nodup := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,works_sound (by decide)⟩

#print axioms oneSlotInsufficient
#print axioms sevenCannotForceCore
end SharpSlots
