import Mathlib.Data.Nat.Notation

namespace OffsetDeficit

abbrev Term := Int × Int

def weight (a : Term) : Int := a.1
def coef (a : Term) : Int := a.2
def signed (a : Term) : Int := a.1 * a.2
def deficit (a : Term) : Int := a.1 * (1 - a.2)
def digit (a : Term) : Int := 1 - a.2

theorem deficit_identity (xs : List Term) :
    (xs.map deficit).sum = (xs.map weight).sum - (xs.map signed).sum := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, deficit, weight, signed, Int.mul_sub, Int.mul_one]
    omega

theorem digit_count (xs : List Term) :
    (xs.map digit).sum = (xs.length : Int) - (xs.map coef).sum := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.ofNat_add, ih, digit, coef]
    omega

theorem nonneg_term (a : Term) (h : 0 ≤ a.1 ∧ a.2 ≤ 1) : 0 ≤ deficit a := by
  exact Int.mul_nonneg h.1 (by omega)

theorem nonneg_sum (xs : List Term)
    (h : ∀ a ∈ xs, 0 ≤ a.1 ∧ a.2 ≤ 1) : 0 ≤ (xs.map deficit).sum := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    have ha := nonneg_term a (h a (by simp))
    have hs := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem term_le_sum (xs : List Term) (a : Term) (ha : a ∈ xs)
    (h : ∀ b ∈ xs, 0 ≤ b.1 ∧ b.2 ≤ 1) : deficit a ≤ (xs.map deficit).sum := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    have hb := nonneg_term b (h b (by simp))
    have hs : ∀ c ∈ xs, 0 ≤ c.1 ∧ c.2 ≤ 1 := fun c hc => h c (by simp [hc])
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · have hh := nonneg_sum xs hs
      omega
    · have hh := ih ha hs
      omega

theorem forced_from_deficit (xs : List Term) (a : Term) (ha : a ∈ xs)
    (h : ∀ b ∈ xs, 0 ≤ b.1 ∧ b.2 ≤ 1)
    (hlarge : (xs.map deficit).sum < a.1) : a.2 = 1 := by
  have hle := term_le_sum xs a ha h
  have hbound := h a ha
  by_cases hn : a.2 = 1
  · exact hn
  · have hd : 1 ≤ 1 - a.2 := by omega
    have hh := Int.mul_le_mul_of_nonneg_left hd hbound.1
    simp only [Int.mul_one] at hh
    change a.1 * (1 - a.2) ≤ (xs.map deficit).sum at hle
    omega

end OffsetDeficit

#print axioms OffsetDeficit.deficit_identity
#print axioms OffsetDeficit.digit_count
#print axioms OffsetDeficit.forced_from_deficit
