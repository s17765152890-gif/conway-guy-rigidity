import SixthNoDifference
namespace Sixth
open Early GapRollback JungPersistence JungEntry ConwayGuy

structure Checks (n : Nat) (d : Int) : Prop where
  left : pool n < weight n + d
  right : pool n < 3 * weight n - d
  zero : Excluded n 0 (-d)
  one : Excluded n 1 (weight n - d)
  two : Excluded n 2 (2 * weight n - d)

theorem checks_sound {n d : Nat} (test : Checks n d) :
    ¬ FixedTotal.InD (core n n) d := by
  rintro ⟨u,hu,v,hv,e⟩
  obtain ⟨f,a,g,_⟩ := Early.lift (n:=n) (Nat.le_refl n) (t:=(d:Int)) ⟨u,hu,v,hv,by omega⟩
  rw [expand] at g
  have neg : Small n (fun i => -f i) := by
    intro i hi
    have := a.1 i hi
    dsimp; omega
  have bot := (cap neg).1
  rw [negMoment] at bot
  have top := (cap a.1).1
  have l := test.left
  have r := test.right
  have nn : 0≤weight n := Int.ofNat_nonneg _
  by_cases low : moment f unitWeight n ≤ -1
  · have := Int.mul_le_mul_of_nonneg_right low nn
    omega
  by_cases high : 3 ≤ moment f unitWeight n
  · have := Int.mul_le_mul_of_nonneg_right high nn
    omega
  rcases (show moment f unitWeight n=0 ∨ moment f unitWeight n=1 ∨ moment f unitWeight n=2 by omega) with h|h|h
  · rw [h] at g
    exact test.zero f a h (by omega)
  · rw [h] at g
    exact test.one f a h (by omega)
  · rw [h] at g
    exact test.two f a h (by omega)

theorem xy_values {n : Nat} (lo : 48≤n) :
    ((cgU n-delta 6 : Nat) : Int) = weight n - 8370804628154 ∧
    (y n 6 : Int) = weight n + 8370804628152 := by
  have upper := cgU_mono lo
  have a := w48
  have b := w45
  unfold weight at *
  unfold y delta
  rw [show K 6=45 by decide]
  omega

theorem close_window {n : Nat} (lo : 48≤n) (hi : n≤58)
    (xTest : Checks n ((cgU n-delta 6 : Nat) : Int)) (yTest : Checks n (y n 6)) :
    (sums (replacement 6 n)).Nodup := by
  have xy := xy_values lo
  have a : cgU n-delta 6 < y n 6 := by omega
  have total : cgU n-delta 6 + y n 6 = cgU n+(cgU n-2) := by
    unfold weight at xy
    omega
  have t := FixedTotal.three_tests (Early.original n (by omega)) total (Nat.ne_of_lt a)
  apply t.mpr
  refine ⟨checks_sound xTest,checks_sound yTest,?_⟩
  rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt a),Nat.zero_add]
  exact no_difference lo hi

#print axioms checks_sound
#print axioms close_window
end Sixth

