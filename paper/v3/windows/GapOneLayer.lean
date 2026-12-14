import GapCarry
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy DigitTransfer

/-- A reflected mirror at the later triangle is the precise substitute
for a union of earlier mirrors with the original signs. -/
theorem inverse_late {q : Nat} {s δ : Int} (hq : 6≤q)
    (hs : s=1 ∨ s= -1) (hd : 6≤δ) (h : Mirror q (-s) (-δ)) :
    ∃ p, 5≤p ∧ p+3≤q ∧ Mirror p s δ := by
  let m := T q
  have large : 21≤m := tri_mono hq
  obtain ⟨a,b,r,w,t⟩ := h
  change Rep cgU m a b at r
  change (a:Int)=E m+50*(-s) at w
  change (b:Int)=(m:Int)-3-(-δ) at t
  obtain ⟨v,bi,pin,st,tail,dt⟩ := encode r m (Nat.le_refl m)
  let y := raise v m 1
  have shift (i : Nat) (le : i≤m) : y i=v i+1 := by simp [y,raise,le]
  have free : Free m y := by
    refine ⟨?_,?_⟩
    · rw [shift 2 (by omega),shift 3 (by omega),pin]
    · intro j lo hi
      rw [shift j (by omega),shift (j+1) hi]
      have ⟨lb,ub⟩ := st j lo hi
      unfold UnitStep; omega
  have last : 0<y m := by rw [shift _ (by omega),tail _ (by omega)]; decide
  have first : y 1=δ := by
    rw [shift 1 (by omega),bi,CDescent.slot_count (by omega)]; omega
  have weight : dot m y= -50*s := by
    unfold y; rw [raise_dot v (Nat.le_refl m),Int.one_mul]
    unfold E at w; omega
  obtain ⟨p,hp,tm,mir,_,_⟩ := high_cut free (by omega) last hs hd first weight
  have reach : c (T (p+1))<m := by
    by_cases le : m≤c (T (p+1))
    · have := max_iff.mp le; omega
    omega
  rw [c_tri (by omega)] at reach
  have sep : p+3≤q := by
    by_cases hq' : q≤p+1+1
    · have z := tri_mono hq'
      change T (p+1+1)<T q at reach
      omega
    omega
  exact ⟨p,hp,sep,mir⟩

theorem late_iff {q : Nat} {s δ : Int} (hq : 6≤q) (hs : s=1 ∨ s= -1)
    (hd : 6≤δ) : Mirror q (-s) (-δ) ↔ ∃ p, 5≤p ∧ p+3≤q ∧ Mirror p s δ := by
  refine ⟨inverse_late hq hs hd,?_⟩
  rintro ⟨p,hp,pq,hit⟩
  exact change_sign (by omega) pq hit

/-- Complete high spectrum in one test at triangle k−l+1.
Use the opposite signs. No nesting of equal-sign spectra is assumed. -/
theorem high_one_layer {k l : Nat} {s δ : Int} (hk : 5≤k) (hl : l≤k+1)
    (hs : s=1 ∨ s= -1) (hd : 6≤δ) :
    Spectrum k l s δ ↔ l+7≤k ∧ Mirror (k+1-l) (-s) (-δ) := by
  constructor
  · intro h
    have sep := (high_iff hk hl hs).mp ⟨δ,hd,h⟩
    obtain ⟨p,hp,bd,mir⟩ := (high_spectrum hk hl hs hd).mp h
    exact ⟨sep,change_sign (by omega) (by omega) mir⟩
  · rintro ⟨sep,h⟩
    obtain ⟨p,hp,bd,mir⟩ := inverse_late (by omega) hs hd h
    exact spread (by omega : 2≤p) (by omega) mir

/-- The later triangle may be taken with its entire last row deleted. -/
theorem high_short {k l : Nat} {s δ : Int} (hk : 5≤k) (hl : l≤k+1)
    (hs : s=1 ∨ s= -1) (hd : 6≤δ) :
    Spectrum k l s δ ↔ l+7≤k ∧ ShortMirror (k-l) (-s) (-δ) := by
  constructor
  · intro h
    have sep := (high_iff hk hl hs).mp ⟨δ,hd,h⟩
    obtain ⟨p,hp,bd,mir⟩ := (high_spectrum hk hl hs hd).mp h
    refine ⟨sep,?_⟩
    have lift (n : Nat) (le : p+2≤n) : ShortMirror n (-s) (-δ) := by
      induction le with
      | refl => exact reflect_step (by omega) mir
      | @step n prev ih =>
        change p+2≤n at prev
        exact ShortMirror.next (by omega) ih
    exact lift _ (by omega)
  · rintro ⟨sep,h⟩
    apply (high_one_layer hk hl hs hd).mpr
    refine ⟨sep,?_⟩
    rw [show k+1-l=k-l+1 by omega]
    exact h.toMirror

theorem high_short_at {j : Nat} {s δ : Int} (hj : 23≤j) (hs : s=1 ∨ s= -1)
    (hd : 6≤δ) :
    let k := b j-2
    let l := cgP j-T k
    OffsetAt j s δ ↔ l+7≤k ∧ ShortMirror (k-l) (-s) (-δ) := by
  obtain ⟨hk,hl,form⟩ := j_index hj
  dsimp only
  conv => lhs; rw [form]
  rw [indexed (by omega : 2≤b j-2) hl,high_short hk hl hs hd]

#print axioms inverse_late
#print axioms late_iff
#print axioms high_one_layer
#print axioms high_short
#print axioms high_short_at
end CGGap
