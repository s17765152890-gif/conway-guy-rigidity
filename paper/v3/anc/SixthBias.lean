import Sixth
namespace Sixth
open Early GapRollback JungPersistence JungEntry ConwayGuy

theorem negMoment (f : Sign) (n : Nat) :
    moment (fun i => -f i) weight n = - moment f weight n := by
  induction n with
  | zero => simp [moment]
  | succ n ih => rw [moment,moment,ih,Int.neg_mul]; omega

theorem bias_window {n : Nat} {f : Sign} (lo : 48≤n) (hi : n≤58)
    (g : Gap n (target 6) f) :
    moment f unitWeight n = -1 ∨ moment f unitWeight n = 0 ∨
      (moment f unitWeight n = 1 ∧ 56≤n) := by
  have sm : Small n (fun i => -f i) := by
    intro i h
    have := g.1.1 i h
    dsimp; omega
  have bot := (cap sm).1
  rw [negMoment] at bot
  have top := (cap g.1.1).1
  have v := g.2
  rw [expand] at v
  have lim := limits lo hi
  have lw : weight 48 ≤ weight n := Int.ofNat_le.mpr (cgU_mono lo)
  rw [w48] at lw
  have td : target 6 = 16741609256306 := by unfold target; rw [show K 6=45 by decide,w45]; decide
  have mx : (if n<56 then (0:Int) else weight (cut n)) ≤ weight 47 := by
    split
    · rw [w47]; decide
    · exact Int.ofNat_le.mpr (cgU_mono (by unfold cut; split <;> first | omega | (split <;> omega)))
  rw [w47] at mx
  have nn : 0≤weight n := by omega
  by_cases a : moment f unitWeight n ≤ -2
  · have := Int.mul_le_mul_of_nonneg_right a nn
    by_cases h : n<56
    · rw [if_pos h] at lim; omega
    have l : weight 56 ≤ weight n := Int.ofNat_le.mpr (cgU_mono (by omega))
    rw [w56] at l
    omega
  by_cases b : 2 ≤ moment f unitWeight n
  · have := Int.mul_le_mul_of_nonneg_right b nn
    omega
  by_cases c : moment f unitWeight n=1
  · exact Or.inr (Or.inr ⟨c,(forced lo hi g c).1⟩)
  omega

theorem last_rollback {f : Sign} (g : Gap 58 (target 6) f)
    (b : moment f unitWeight 58=1) :
    Gap 57 (target 6) (backOne 57 f) ↔ f 46≤0 := by
  have h := reverse_witness (by decide) (by decide) g b
  exact witness_back_iff (m:=6) (by decide) h

#print axioms bias_window
#print axioms last_rollback
end Sixth

