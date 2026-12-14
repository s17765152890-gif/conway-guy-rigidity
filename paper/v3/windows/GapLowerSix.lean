import GapWords
namespace CGGap
open ConwayGuy BohmanWindow DigitTransfer

/-- The extension also works at l=k−1, with the second 2 at the
last index before T(k+1). -/
theorem core_right {k l : Nat} {s δ : Int} (hk : 3≤k) (hl : l≤k-1)
    (h : Core k l s δ) : Core (k+1) (l+1) s δ := by
  have a := tri_step k
  have low := tri_lower (by omega : 2≤k)
  have p := (Z.add h low 2 (by decide)).ones (by omega)
    (by omega : T k+1≤T k+l+1)
  have r := (p.add (by omega) 2 (by decide)).ones (by omega)
    (by omega : T k+l+1+1≤T (k+1))
  have x := block_identity (by omega : 2≤k) (by omega : l≤k+1)
  have z := triangleMass.eq_2 k
  have p1 := P.eq_2 (T k)
  have p2 := P.eq_2 (T k+l+1)
  simp only [Nat.succ_eq_add_one] at p1 p2 z
  have eb := triE (by omega : 2≤k)
  have m := mass_full (tri_lower (by omega : 2≤k+1))
  have t : triangleMass k=triangleMass (k-1)+cgU (T k) := by
    conv => lhs; rw [←Nat.sub_add_cancel (by omega : 1≤k),triangleMass]
    rw [Nat.sub_add_cancel (by omega : 1≤k)]
  unfold E at eb
  unfold Core
  rw [show T (k+1)+(l+1)+1=T (k+1)+2+l by omega]
  apply Z.change r <;> omega


theorem low6_base {l : Nat} {s : Int} (hl : l<4) (hs : s=1 ∨ s= -1) :
    Core 4 l s (-6) := by
  have casesL : l=0 ∨ l=1 ∨ l=2 ∨ l=3 := by omega
  rcases hs with rfl|rfl <;> rcases casesL with rfl|rfl|rfl|rfl
  · exact word_cert 1111120000 10 (by decide) (by decide) (by decide)
  · exact word_cert 1112120000 10 (by decide) (by decide) (by decide)
  · exact word_cert 1122120000 10 (by decide) (by decide) (by decide)
  · exact word_cert 1222120000 10 (by decide) (by decide) (by decide)
  · exact word_cert 2012200000 10 (by decide) (by decide) (by decide)
  · exact word_cert 2021201000 10 (by decide) (by decide) (by decide)
  · exact word_cert 2111202000 10 (by decide) (by decide) (by decide)
  · exact word_cert 2211202000 10 (by decide) (by decide) (by decide)

theorem low6_core {k l : Nat} {s : Int} (hk : 4≤k) (hl : l<k)
    (hs : s=1 ∨ s= -1) : Core k l s (-6) := by
  induction hk generalizing l with
  | refl => exact low6_base hl hs
  | @step k hk ih =>
    change 4≤k at hk
    change l<k+1 at hl
    cases l with
    | zero => exact core_stay (by omega : 3≤k) (ih (by omega : 0<k))
    | succ l => exact core_right (by omega : 3≤k) (by omega : l≤k-1) (ih (by omega : l<k))

theorem low6_special {l : Nat} (hl : 5≤l) (hu : l≤6) :
    Spectrum 5 l 1 (-6) := by
  have z : l=5 ∨ l=6 := by omega
  rcases z with rfl|rfl
  · exact word_cert 1111122222120000 16 (by decide) (by decide) (by decide)
  · exact word_cert 2111122222120000 16 (by decide) (by decide) (by decide)

/-- For the positive sign in the first block the low six extends
two positions farther. -/
theorem low6_iff {k l : Nat} {s : Int} (hk : 5≤k) (hl : l≤k+1)
    (hs : s=1 ∨ s= -1) : Spectrum k l s (-6) ↔ l<k ∨ (k=5 ∧ s=1) := by
  constructor
  · intro h
    apply Classical.byContradiction; intro no
    exact lower_edge_excluded hk (by omega) hl hs (by omega) h
  · rintro (early|⟨rfl,rfl⟩)
    · exact Core.spectrum (low6_core (by omega) early hs)
    · by_cases z : l<5
      · exact Core.spectrum (low6_core (by decide) z (Or.inl rfl))
      exact low6_special (by omega) hl

#print axioms core_right
#print axioms low6_core
#print axioms low6_iff
end CGGap
