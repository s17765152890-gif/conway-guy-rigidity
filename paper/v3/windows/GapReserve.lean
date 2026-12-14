import GapLowerSix
namespace CGGap
open ConwayGuy BohmanWindow DigitTransfer

/-- The penultimate target less u[T k]. -/
def baseWeight (k : Nat) (s : Int) : Int :=
  P (T k) + 2*triangleMass (k-1) - 4 - 50*s

def baseCount (k : Nat) (δ : Int) : Int := (T k:Int)+2*k-2+δ

def Reserve (k : Nat) (s δ : Int) : Prop :=
  Z (T k) (baseWeight k s + cgU (T (k-1))) (baseCount k δ + 1)

theorem tri_double {k : Nat} (hk : 2≤k) :
    (cgU (T k+1):Int)+cgU (T (k-1))=2*cgU (T k) := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  simp only [Nat.succ_eq_add_one] at hk ⊢
  have e := cgU_rec_add (by have := tri_lower hk; omega : 2≤T (p+1)+1)
  have g := guide_block (p-1) p (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤p),
      show T p+2+p=T (p+1)+1 by have := tri_step p; omega,
      show T (p-1)+p=T p by
        have a := tri_step (p-1)
        rw [Nat.sub_add_cancel (by omega : 1≤p)] at a; omega] at g
  rw [g,Nat.add_sub_cancel] at e
  rw [Nat.add_sub_cancel]
  omega

/-- Position T k takes a 1 for the target, a 2 for the next reserve.
The double at T k+1 discharges the carry at T(k-1). -/
theorem reserve_step {k : Nat} {s δ : Int} (hk : 4≤k)
    (h : Reserve k s δ) :
    Z (T (k+1)) (baseWeight (k+1) s) (baseCount (k+1) δ) ∧
    Reserve (k+1) s δ := by
  have a := tri_step k
  have low := tri_lower (by omega : 2≤k)
  have carry := tri_double (by omega : 2≤k)
  have p := P.eq_2 (T k)
  have r := P.eq_2 (T k+1)
  have t : triangleMass k = triangleMass (k-1) + cgU (T k) := by
    conv => lhs; rw [←Nat.sub_add_cancel (by omega : 1≤k),triangleMass]
    rw [Nat.sub_add_cancel (by omega : 1≤k)]
  unfold Reserve baseWeight baseCount at *
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel] at *
  constructor
  · have z := ((Z.add h low 1 (by decide)).add (by omega) 2 (by decide)).ones (by omega)
      (by omega : T k+1+1≤T (k+1))
    apply Z.change z <;> omega
  · have z := ((Z.add h low 2 (by decide)).add (by omega) 2 (by decide)).ones (by omega)
      (by omega : T k+1+1≤T (k+1))
    apply Z.change z <;> omega

theorem reserve_seed {s : Int} (hs : s=1 ∨ s= -1) : Reserve 4 s (-8) := by
  rcases hs with rfl|rfl
  · exact word_cert 1112121000 10 (by decide) (by decide) (by decide)
  · exact word_cert 1221120000 10 (by decide) (by decide) (by decide)

theorem reserve8 {k : Nat} {s : Int} (hk : 4≤k) (hs : s=1 ∨ s= -1) :
    Reserve k s (-8) := by
  induction hk with
  | refl => exact reserve_seed hs
  | @step k h ih => exact (reserve_step h ih).2

theorem final_two {k l : Nat} {s δ : Int} (hk : 4≤k) (hl : k≤l) (hu : l≤k+1)
    (h : Z (T k) (baseWeight k s) (baseCount k δ)) :
    Spectrum k l s δ := by
  have a := tri_step k
  have low := tri_lower (by omega : 2≤k)
  have t : triangleMass k = triangleMass (k-1) + cgU (T k) := by
    conv => lhs; rw [←Nat.sub_add_cancel (by omega : 1≤k),triangleMass]
    rw [Nat.sub_add_cancel (by omega : 1≤k)]
  unfold baseWeight baseCount at h
  unfold Spectrum
  rcases (show l=k ∨ l=k+1 by omega) with eq|eq <;> subst l
  · have z := (h.add low 1 (by decide)).pad (by omega : T k+1≤T k+k)
    have y := triE (by omega : 2≤k)
    rw [show T k+k+1=T (k+1) by omega,y]
    apply Z.change z <;> omega
  · have z := (h.add low 2 (by decide)).pad (by omega : T k+1≤T k+(k+1))
    have y := triE_next (by omega : 2≤k)
    rw [show T k+(k+1)+1=T (k+1)+1 by omega,y]
    apply Z.change z <;> omega

theorem low8_edge {k l : Nat} {s : Int} (hk : 5≤k) (hl : k≤l) (hu : l≤k+1)
    (hs : s=1 ∨ s= -1) : Spectrum k l s (-8) := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  exact final_two (by omega) hl hu
    (reserve_step (by omega : 4≤p) (reserve8 (by omega) hs)).1

#print axioms tri_double
#print axioms reserve_step
#print axioms final_two
#print axioms low8_edge
end CGGap
