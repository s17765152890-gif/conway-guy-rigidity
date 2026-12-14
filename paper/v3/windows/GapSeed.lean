import GapLift
namespace CGGap
open BohmanWindow ConwayGuy DigitTransfer

theorem core_stay {k : Nat} {s δ : Int} (hk : 3≤k)
    (h : Core k 0 s δ) : Core (k+1) 0 s δ := by
  have a := tri_step k
  have low := tri_lower (by omega : 2≤k)
  have p := Z.add h low 1 (by decide)
  have r := (p.add (by omega) 2 (by decide)).ones (by omega)
    (by omega : T k+1+1≤T (k+1))
  have x := triE_next (by omega : 2≤k)
  have z := triangleMass.eq_2 k
  have p1 := P.eq_2 (T k)
  have p2 := P.eq_2 (T k+1)
  simp only [Nat.succ_eq_add_one,Nat.add_zero] at r p1 p2 z
  have eb := triE (by omega : 2≤k)
  have m := mass_full (tri_lower (by omega : 2≤k+1))
  have n := mass_full (by omega : 3≤T k+1)
  have t : triangleMass k=triangleMass (k-1)+cgU (T k) := by
    conv => lhs; rw [←Nat.sub_add_cancel (by omega : 1≤k),triangleMass]
    rw [Nat.sub_add_cancel (by omega : 1≤k)]
  unfold E at eb
  have y : E (T k+1)=(mass cgU (T k+1):Int)-cgU (T k+1) := rfl
  unfold Core
  simp only [Nat.add_zero]
  apply Z.change r <;> omega

/-- A witness on any eligible smaller triangle suffices, at the exact same offset. -/
theorem spread {k l p : Nat} {s δ : Int} (hp : 2≤p) (bd : p+2+l≤k)
    (h : Mirror p s δ) : Spectrum k l s δ := by
  apply Core.spectrum
  have start := mirror_core hp h
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    by_cases b : k+1=p+2
    · rw [show l=0 by omega,b]; exact start
    cases l with
    | zero => exact core_stay (by omega) (ih (by omega : p+2+0≤k))
    | succ l => exact core_next (by omega) (by omega) (ih (by omega : p+2+l≤k))

/-- Explicit ten-slot seeds. Positions 0,2 are skipped and positions 10..14 are zero. -/
theorem seed {s : Int} (hs : s=1 ∨ s= -1) : Mirror 5 s 6 := by
  have z : Rep cgU 4 0 0 := pad Rep.nil (by decide)
  rcases hs with rfl|rfl
  · have z5 := pad z (by decide : 4≤5)
    have z6 := Rep.step (d:=2) z5 (by decide) (by decide)
    have z7 := Rep.step (d:=1) z6 (by decide) (by decide)
    have z8 := Rep.step (d:=1) z7 (by decide) (by decide)
    have z9 := pad z8 (by decide : 8≤9)
    have z10 := Rep.step (d:=2) z9 (by decide) (by decide)
    exact ⟨_,_,pad z10 (by decide : 10≤T 5),by decide,by decide⟩
  · have z5 := Rep.step (d:=2) z (by decide) (by decide)
    have z6 := Rep.step (d:=1) z5 (by decide) (by decide)
    have z7 := pad z6 (by decide : 6≤7)
    have z8 := Rep.step (d:=1) z7 (by decide) (by decide)
    have z9 := Rep.step (d:=1) z8 (by decide) (by decide)
    have z10 := Rep.step (d:=1) z9 (by decide) (by decide)
    exact ⟨_,_,pad z10 (by decide : 10≤T 5),by decide,by decide⟩

theorem high_six {k l : Nat} {s : Int} (hs : s=1 ∨ s= -1) (h : l+7≤k) :
    Spectrum k l s 6 := spread (by decide : 2≤5) (by omega) (seed hs)

#print axioms spread
#print axioms high_six
end CGGap
