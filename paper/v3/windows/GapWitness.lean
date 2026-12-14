import GapThree
namespace CGGap
open BohmanWindow ConwayGuy DigitTransfer

/-- The guide just before each triangular step. -/
theorem last_rec {r : Nat} (hr : 6≤r) :
    (cgU (K r):Int)+cgU (H r-1)=2*cgU (K r-1) := by
  obtain ⟨_,_,_⟩ := sizes (by omega : 5≤r)
  have e := cgU_rec_add (by omega : 2≤K r)
  rw [show cgP (K r)=H r-1 by have := (k_guide hr).1; omega] at e
  omega

/-- Start a row by 2, fill its interior with 1, end with 0. -/
theorem pulse {a b : Nat} {q t : Int} (ha : 3≤a) (le : a+2≤b)
    (z : Z a q t) :
    Z b (q+retained b-retained a+cgU a-cgU (b-1)) (t+b-a) := by
  have p := (z.add ha 2 (by decide)).ones (by omega) (by omega : a+1≤b-1)
  have f := mass_full ha
  have g := mass_full (by omega : 3≤b)
  have x := P.eq_2 a
  have y := P.eq_2 (b-1)
  rw [show (b-1).succ=b by omega] at y
  simp only [Nat.succ_eq_add_one] at x
  unfold retained
  apply Z.change (p.pad (by omega : b-1≤b)) <;> omega

/-- A fixed ten-position seed suffices in all later dimensions. -/
theorem pulse_core {p : Nat} (hp : 4≤p) :
    Z (T p) (retained (T p)+50-cgU (T p)+cgU (T p-1)) (T p) := by
  induction hp with
  | refl => exact word_cert 122021020 10 (by decide) (by decide) (by decide)
  | @step p hp ih =>
    change 4≤p at hp
    have a := tri_step p
    have e : (cgU (T (p+1)):Int)+cgU (T p-1)=2*cgU (T (p+1)-1) := by
      by_cases low : p=4
      · subst p; decide
      have t := last_rec (by omega : 6≤p+1)
      unfold H K at t
      rwa [Nat.add_sub_cancel] at t
    have b := pulse (tri_lower (by omega : 2≤p)) (by omega : T p+2≤T (p+1)) ih
    simp only [Nat.succ_eq_add_one]
    apply Z.change b <;> omega

theorem Z.twos {a b : Nat} {q t : Int} (z : Z a q t) (ha : 3≤a) (le : a≤b) :
    Z b (q+2*(retained b-retained a)) (t+2*((b:Int)-a)) := by
  induction le with
  | refl => simpa using z
  | @step b hb ih =>
    change a≤b at hb
    have r := ih.add (by omega) 2 (by decide)
    change Z (b+1) (q+2*(retained (b+1)-retained a)) (t+2*(((b+1:Nat):Int)-a))
    unfold retained at *
    rw [mass,if_neg (by omega : ¬(b=0 ∨ b=2)),Int.natCast_add]
    apply Z.change r <;> omega

/-- 2 on H..K−2, then 0,2,2 and a zero tail. -/
theorem late_four {r : Nat} (hr : 6≤r) : Late r 4 := by
  obtain ⟨a,k,l⟩ := sizes (by omega : 5≤r)
  have x := pulse_core (by omega : 4≤r-1)
  change Z (H r) (retained (H r)+50-cgU (H r)+cgU (H r-1)) (H r) at x
  have z := x.twos (by omega) (by omega : H r≤K r-1)
  have y := ((z.pad (by omega : K r-1≤K r)).add (by omega) 2 (by decide)).add (by omega) 2 (by decide)
  have q := (late_id hr).2.2.2
  have e := last_rec hr
  have w := (weights (by omega : 5≤r)).1
  have f := cgU_rec_add (by omega : 2≤K r+2)
  rw [show K r+2-1=K r+1 by omega,(k_guide hr).2] at f
  have u := tri_double (by omega : 2≤r)
  change (cgU (K r+1):Int)+cgU (H r)=2*cgU (K r) at u
  have mp : retained (K r)=retained (K r-1)+cgU (K r-1) := by
    unfold retained
    conv => lhs; rw [←Nat.sub_add_cancel (by omega : 1≤K r),mass]
    rw [if_neg (by omega : ¬(K r-1=0 ∨ K r-1=2)),Int.natCast_add]
  unfold BWeight at q
  unfold Late
  apply Z.change (y.pad (by omega : K r+1+1≤L r+4)) <;> omega

theorem late_iff_four {r s : Nat} (hr : 6≤r) (lo : 1≤s) (hi : s≤4) :
    Late r s ↔ s=4 := by
  constructor
  · intro h
    by_cases e : s=4
    · exact e
    exact False.elim (late_three_absent hr lo (by omega) h)
  · rintro rfl; exact late_four hr

#print axioms last_rec
#print axioms pulse
#print axioms pulse_core
#print axioms late_four
#print axioms late_iff_four
end CGGap
