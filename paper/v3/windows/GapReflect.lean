import GapCentral
namespace CGGap
open BohmanWindow ConwayGuy DigitTransfer

/-- Mirror at p+1 supported strictly below T p. -/
def ShortMirror (p : Nat) (s δ : Int) : Prop :=
  Z (T p) (E (T (p+1))+50*s) ((T (p+1):Int)-3-δ)

theorem ShortMirror.toMirror {p : Nat} {s δ : Int} (h : ShortMirror p s δ) :
    Mirror (p+1) s δ := Z.pad h (tri_mono (Nat.le_succ p))

theorem reflect_bridge {p : Nat} (hp : 2≤p) :
    E (T (p+1+1)+1)+E (T p) = 2*(mass cgU (T (p+1)):Int) := by
  have a := triE hp
  have b := triE_next (by omega : 2≤p+1)
  have c := triangleMass.eq_2 p
  have d : triangleMass p=triangleMass (p-1)+cgU (T p) := by
    conv => lhs; rw [←Nat.sub_add_cancel (by omega : 1≤p),triangleMass]
    rw [Nat.sub_add_cancel (by omega : 1≤p)]
  have x := mass_full (tri_lower hp)
  have y := mass_full (tri_lower (by omega : 2≤p+1))
  simp only [Nat.succ_eq_add_one] at c
  unfold E at *
  omega

theorem reflect_step {p : Nat} {s δ : Int} (hp : 2≤p) (h : Mirror p s δ) :
    ShortMirror (p+2) (-s) (-δ) := by
  have a := tri_step p
  have b := tri_step (p+1)
  have c := tri_step (p+1+1)
  have small := tri_lower hp
  have z := (Z.pad h (by omega : T p≤T (p+1))).reflect (by omega)
  have y := z.ones (by omega) (by omega : T (p+1)≤T (p+1+1))
  have e := reflect_bridge hp
  have f := triE_next (by omega : 2≤p+1)
  have g := triE (by omega : 2≤p+1+1)
  rw [Nat.add_sub_cancel] at g
  unfold ShortMirror
  rw [show p+2=p+1+1 by omega]
  apply Z.change y <;> omega

theorem ShortMirror.next {p : Nat} {s δ : Int} (hp : 2≤p)
    (h : ShortMirror p s δ) : ShortMirror (p+1) s δ := by
  have a := tri_step p
  have b := tri_step (p+1)
  have low := tri_lower hp
  have z := (Z.add h low 2 (by decide)).ones (by omega) (by omega : T p+1≤T (p+1))
  have prev := triE hp
  have nxt := triE (by omega : 2≤p+1)
  rw [Nat.add_sub_cancel] at nxt
  have d : triangleMass p=triangleMass (p-1)+cgU (T p) := by
    conv => lhs; rw [←Nat.sub_add_cancel (by omega : 1≤p),triangleMass]
    rw [Nat.sub_add_cancel (by omega : 1≤p)]
  have e := P.eq_2 (T p)
  simp only [Nat.succ_eq_add_one] at e
  unfold ShortMirror
  apply Z.change z <;> omega

/-- Three levels suffice to change both signs. Each further step can
append a 2 followed by ones without changing the signs. -/
theorem change_sign {p q : Nat} {s δ : Int} (hp : 2≤p) (hq : p+3≤q)
    (h : Mirror p s δ) : Mirror q (-s) (-δ) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
  have b : p+2≤q := by omega
  apply ShortMirror.toMirror
  clear hq
  induction b with
  | refl => exact reflect_step hp h
  | @step q le ih =>
    change p+2≤q at le
    exact ShortMirror.next (by omega) ih

theorem same_sign {p q : Nat} {s δ : Int} (hp : 2≤p) (hq : p+6≤q)
    (h : Mirror p s δ) : Mirror q s δ := by
  have v := change_sign hp (by omega : p+3≤p+3) h
  have w := change_sign (by omega) (by omega : p+3+3≤q) v
  simpa using w

/-- At most six trailing triangles are needed for the entire high side.
All offset and sign parameters stay fixed. -/
theorem high_six_layers {k l : Nat} {s δ : Int} (hk : 5≤k) (hl : l≤k+1)
    (hs : s=1 ∨ s= -1) (hd : 6≤δ) :
    Spectrum k l s δ ↔ ∃ p, 5≤p ∧ p+2+l≤k ∧ k<p+8+l ∧ Mirror p s δ := by
  rw [high_spectrum hk hl hs hd]
  constructor
  · rintro ⟨p,hp,bd,hit⟩
    by_cases recent : k<p+8+l
    · exact ⟨p,hp,bd,recent,hit⟩
    · exact ⟨k-2-l,by omega,by omega,by omega,same_sign (by omega) (by omega) hit⟩
  · rintro ⟨p,hp,bd,_,hit⟩
    exact ⟨p,hp,bd,hit⟩

#print axioms reflect_bridge
#print axioms reflect_step
#print axioms ShortMirror.next
#print axioms change_sign
#print axioms same_sign
#print axioms high_six_layers
end CGGap
