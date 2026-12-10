import Lab

namespace Overlap

theorem combineFilters {p : Nat → Bool} (l : List Nat)
    (a : (l.filter p).Nodup) (b : (l.filter (fun x => !(p x))).Nodup) : l.Nodup := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    cases h : p x <;> simp [List.filter_cons, h] at a b
    · exact List.nodup_cons.mpr ⟨fun hx => b.1 (by simp [hx, h]), ih a b.2⟩
    · exact List.nodup_cons.mpr ⟨fun hx => a.1 (by simp [hx, h]), ih a.2 b⟩

def check : Nat → List Nat → Bool
  | 0, l => decide (l.length ≤ 1)
  | n + 1, l =>
    check n (l.filter (fun x => x.testBit n)) &&
    check n (l.filter (fun x => !(x.testBit n)))

theorem checked (n : Nat) (l : List Nat) (h : check n l = true) : l.Nodup := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => exact .nil
    | cons a t =>
      cases t with
      | nil => simp
      | cons b t => simp [check] at h
  | succ n ih =>
    exact combineFilters l (ih _ (Bool.and_eq_true_iff.mp h).1)
      (ih _ (Bool.and_eq_true_iff.mp h).2)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem witness718 :
    (sums [285,510,550,570,581,587,590,592,593,594,718]).Nodup := by
  apply checked 13
  decide

#print axioms witness718
end Overlap
