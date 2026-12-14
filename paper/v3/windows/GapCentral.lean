import GapOddFront
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy DigitTransfer

theorem mirror_threshold {p : Nat} {s δ : Int} (hp : 4≤p)
    (hs : s=1 ∨ s= -1) (hd : Inside δ) (hit : Mirror p s δ) :
    distance s δ≤p+2 := by
  rcases hs with rfl | rfl
  · rcases hd with rfl|rfl|rfl|rfl
    · have h : 8≤p := by
        by_cases le : 8≤p
        · exact le
        · exact False.elim (early_mirror hp (by omega) hit)
      change 10≤p+2; omega
    · change 4≤p+2; omega
    · change 5≤p+2; omega
    · change 6≤p+2; omega
  · have high : 5≤p := by
      by_cases eq : p=4
      · subst p; exact False.elim (early_minus hit)
      omega
    rcases hd with rfl|rfl|rfl|rfl
    · change 3≤p+2; omega
    · change 1≤p+2; omega
    · change 7≤p+2; omega
    · change 7≤p+2; omega

theorem odd_necessary {k l : Nat} {s δ : Int} (hk : 5≤k) (hl : l≤k+1)
    (hs : s=1 ∨ s= -1) (hd : Inside δ) (hit : Spectrum k l s δ) :
    l+distance s δ≤k := by
  obtain ⟨q,t,r,w,ct⟩ := hit
  have a := tri_step k
  have low := tri_mono hk
  have five : T 5=15 := by decide
  have ident := block_identity (by omega : 2≤k) hl
  obtain ⟨v,hv,bias,dot,ramp⟩ := to_ramp (s:=s) (δ:=δ)
    (by omega : 3≤T k+l) (by omega : T k+l+2≤T (k+1)+2+l) r (by omega) (by omega)
  by_cases bad : ∃ i, 14≤i ∧ i≤T (k+1)+2+l ∧ rho v (T (k+1)+2+l) i≤0
  · obtain ⟨p,hp,bd,mir⟩ := interrupted hv rfl hk hl ramp hs bias dot bad
    have := mirror_threshold hp hs hd mir
    omega
  · have pos : ∀ i, 14≤i → i≤T (k+1)+2+l → 0<rho v (T (k+1)+2+l) i := by
      intro i lo hi
      apply Classical.byContradiction; intro no
      exact bad ⟨i,lo,hi,by omega⟩
    exact odd_front hv rfl hk hl hs hd bias dot pos (ramp_run hk hl rfl hv ramp)

theorem extend_core {p b k l : Nat} {s δ : Int} (hp : 3≤p) (big : p≤k)
    (hb : b<p) (base : ∀ x, x≤b → Core p x s δ)
    (h : l+p≤k+b) : Spectrum k l s δ := by
  apply Core.spectrum
  induction big generalizing l with
  | refl => exact base l (by omega)
  | @step k hk ih =>
    change p≤k at hk
    cases l with
    | zero => exact core_stay (by omega : 3≤k) (ih (by omega : 0+p≤k+b))
    | succ l => exact core_right (by omega : 3≤k) (by omega : l≤k-1)
                  (ih (by omega : l+p≤k+b))

theorem odd_sufficient {k l : Nat} {s δ : Int} (hk : 5≤k)
    (hs : s=1 ∨ s= -1) (hd : Inside δ) (bd : l+distance s δ≤k) :
    Spectrum k l s δ := by
  rcases hs with rfl|rfl <;> rcases hd with rfl|rfl|rfl|rfl
  · change l+10≤k at bd
    exact spread (by decide : 2≤8) (by omega) mirror_eight
  · change l+4≤k at bd
    refine extend_core (by decide : 3≤4) (by omega) (by decide : 0<4) ?_ (by omega)
    intro x le; rw [show x=0 by omega]
    exact word_cert 222122010 10 (by decide) (by decide) (by decide)
  · change l+5≤k at bd
    refine extend_core (by decide : 3≤5) hk (by decide : 0<5) ?_ (by omega)
    intro x le; rw [show x=0 by omega]
    exact word_cert 111122212212020 15 (by decide) (by decide) (by decide)
  · change l+6≤k at bd
    refine spread (by decide : 2≤4) (by omega) ?_
    exact word_cert 11011000 10 (by decide) (by decide) (by decide)
  · change l+3≤k at bd
    refine extend_core (by decide : 3≤4) (by omega) (by decide : 1<4) ?_ (by omega)
    intro x le
    rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
    · exact word_cert 1212021010 10 (by decide) (by decide) (by decide)
    · exact word_cert 1221022010 10 (by decide) (by decide) (by decide)
  · change l+1≤k at bd
    refine extend_core (by decide : 3≤4) (by omega) (by decide : 3<4) ?_ (by omega)
    intro x le
    rcases (show x=0 ∨ x=1 ∨ x=2 ∨ x=3 by omega) with rfl|rfl|rfl|rfl
    · exact word_cert 1211212020 10 (by decide) (by decide) (by decide)
    · exact word_cert 1212212020 10 (by decide) (by decide) (by decide)
    · exact word_cert 1222212020 10 (by decide) (by decide) (by decide)
    · exact word_cert 2122222020 10 (by decide) (by decide) (by decide)
  · change l+7≤k at bd
    refine spread (by decide : 2≤5) (by omega) ?_
    exact word_cert 221122010 15 (by decide) (by decide) (by decide)
  · change l+7≤k at bd
    refine spread (by decide : 2≤5) (by omega) ?_
    exact word_cert 222011010 15 (by decide) (by decide) (by decide)

/-- Exact answer for the four odd offsets inside the five-count gap. -/
theorem odd_iff {k l : Nat} {s δ : Int} (hk : 5≤k) (hl : l≤k+1)
    (hs : s=1 ∨ s= -1) (hd : Inside δ) :
    Spectrum k l s δ ↔ l+distance s δ≤k :=
  ⟨odd_necessary hk hl hs hd, odd_sufficient hk hs hd⟩

/-- All nine consecutive counts from c−4 to c+4, in the original j indexing. -/
theorem central_nine {j : Nat} {s δ : Int} (hj : 23≤j) (hs : s=1 ∨ s= -1)
    (lo : -4≤δ) (hi : δ≤4) :
    let k := b j-2
    let l := cgP j-T k
    OffsetAt j s δ ↔ Inside δ ∧ l+distance s δ≤k := by
  obtain ⟨hk,hl,form⟩ := j_index hj
  have eq : OffsetAt j s δ ↔ Spectrum (b j-2) (cgP j-T (b j-2)) s δ := by
    conv => lhs; rw [form]
    exact indexed (by omega) hl
  dsimp only
  rw [eq]
  constructor
  · intro h
    by_cases odd : Inside δ
    · exact ⟨odd,odd_necessary hk hl hs odd h⟩
    · unfold Inside at odd
      have even : ∃ z : Int, δ=2*z := ⟨δ/2,by omega⟩
      have := parity_dichotomy hk hl hs even h
      omega
  · rintro ⟨hd,bd⟩
    exact odd_sufficient hk hs hd bd

#print axioms mirror_threshold
#print axioms odd_necessary
#print axioms odd_sufficient
#print axioms odd_iff
#print axioms central_nine
end CGGap
