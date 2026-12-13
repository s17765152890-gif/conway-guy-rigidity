import SixthWindow
namespace Seventh
open Sixth Early GapRollback JungPersistence JungEntry ConwayGuy
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

structure Checks (n : Nat) (d : Int) : Prop where
  left : pool n < 2 * weight n + d
  right : pool n < 3 * weight n - d
  minus : Excluded n (-1) (-weight n - d)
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
  by_cases low : moment f unitWeight n ≤ -2
  · have := Int.mul_le_mul_of_nonneg_right low nn
    omega
  by_cases high : 3 ≤ moment f unitWeight n
  · have := Int.mul_le_mul_of_nonneg_right high nn
    omega
  rcases (show moment f unitWeight n = -1 ∨ moment f unitWeight n = 0 ∨ moment f unitWeight n = 1 ∨ moment f unitWeight n = 2 by omega) with h|h|h|h
  · rw [h] at g
    exact test.minus f a h (by omega)
  · rw [h] at g
    exact test.zero f a h (by omega)
  · rw [h] at g
    exact test.one f a h (by omega)
  · rw [h] at g
    exact test.two f a h (by omega)

theorem xy_values {n : Nat} (lo : 58≤n) :
    ((cgU n-delta 7 : Nat) : Int) = weight n - 8525389679187173 ∧
    (y n 7 : Int) = weight n + 8525389679187171 := by
  have upper := cgU_mono lo
  have a := w58
  have b := w55
  unfold weight at *
  unfold y delta
  rw [show K 7=55 by decide]
  omega

theorem close_window {n : Nat} (lo : 58≤n)
    (xTest : Checks n (weight n - 8525389679187173))
    (yTest : Checks n (weight n + 8525389679187171))
    (dTest : Checks n 17050779358374344) :
    (sums (replacement 7 n)).Nodup := by
  have xy := xy_values lo
  have a : cgU n-delta 7 < y n 7 := by omega
  have total : cgU n-delta 7 + y n 7 = cgU n+(cgU n-2) := by
    unfold weight at xy
    omega
  have t := FixedTotal.three_tests (Early.original n (by omega)) total (Nat.ne_of_lt a)
  apply t.mpr
  refine ⟨checks_sound (by rw [xy.1]; exact xTest), checks_sound (by rw [xy.2]; exact yTest), ?_⟩
  rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt a), Nat.zero_add]
  apply checks_sound
  have e : ((y n 7 - (cgU n-delta 7) : Nat) : Int) = 17050779358374344 := by omega
  rw [e]
  exact dTest

#print axioms checks_sound
#print axioms close_window
theorem w59 : weight 59 = 136238901335799672 := by
  have e : weight 59 + weight 47 = 2 * weight 58 := by
    have h := cgU_rec_add (n:=59) (by decide)
    rw [show cgP 59 = 47 by decide] at h
    change cgU 59 + cgU 47 = 2 * cgU 58 at h
    unfold weight
    omega
  rw [w47,w58] at e
  omega
theorem s60 : pool 60 = 272553107087912182 := by rw [pool,s59,w59]; decide
theorem w60 : weight 60 = 272410968267083196 := by
  have e : weight 60 + weight 48 = 2 * weight 59 := by
    have h := cgU_rec_add (n:=60) (by decide)
    rw [show cgP 60 = 48 by decide] at h
    change cgU 60 + cgU 48 = 2 * cgU 59 at h
    unfold weight
    omega
  rw [w48,w59] at e
  omega
theorem s61 : pool 61 = 544964075354995378 := by rw [pool,s60,w60]; decide
theorem w61 : weight 61 = 544688333577189604 := by
  have e : weight 61 + weight 49 = 2 * weight 60 := by
    have h := cgU_rec_add (n:=61) (by decide)
    rw [show cgP 61 = 49 by decide] at h
    change cgU 61 + cgU 49 = 2 * cgU 60 at h
    unfold weight
    omega
  rw [w49,w60] at e
  omega
theorem s62 : pool 62 = 1089652408932184982 := by rw [pool,s61,w61]; decide
theorem w62 : weight 62 = 1089109592813707700 := by
  have e : weight 62 + weight 50 = 2 * weight 61 := by
    have h := cgU_rec_add (n:=62) (by decide)
    rw [show cgP 62 = 50 by decide] at h
    change cgU 62 + cgU 50 = 2 * cgU 61 at h
    unfold weight
    omega
  rw [w50,w61] at e
  omega
theorem s63 : pool 63 = 2178762001745892682 := by rw [pool,s62,w62]; decide
theorem w63 : weight 63 = 2177685299831508980 := by
  have e : weight 63 + weight 51 = 2 * weight 62 := by
    have h := cgU_rec_add (n:=63) (by decide)
    rw [show cgP 63 = 51 by decide] at h
    change cgU 63 + cgU 51 = 2 * cgU 62 at h
    unfold weight
    omega
  rw [w51,w62] at e
  omega
theorem s64 : pool 64 = 4356447301577401662 := by rw [pool,s63,w63]; decide
theorem w64 : weight 64 = 4354303353320875137 := by
  have e : weight 64 + weight 52 = 2 * weight 63 := by
    have h := cgU_rec_add (n:=64) (by decide)
    rw [show cgP 64 = 52 by decide] at h
    change cgU 64 + cgU 52 = 2 * cgU 63 at h
    unfold weight
    omega
  rw [w52,w63] at e
  omega
theorem s65 : pool 65 = 8710750654898276799 := by rw [pool,s64,w64]; decide
theorem w65 : weight 65 = 8706473263416493315 := by
  have e : weight 65 + weight 53 = 2 * weight 64 := by
    have h := cgU_rec_add (n:=65) (by decide)
    rw [show cgP 65 = 53 by decide] at h
    change cgU 65 + cgU 53 = 2 * cgU 64 at h
    unfold weight
    omega
  rw [w53,w64] at e
  omega
theorem s66 : pool 66 = 17417223918314770114 := by rw [pool,s65,w65]; decide
theorem w66 : weight 66 = 17408681737224080093 := by
  have e : weight 66 + weight 54 = 2 * weight 65 := by
    have h := cgU_rec_add (n:=66) (by decide)
    rw [show cgP 66 = 54 by decide] at h
    change cgU 66 + cgU 54 = 2 * cgU 65 at h
    unfold weight
    omega
  rw [w54,w65] at e
  omega
theorem s67 : pool 67 = 34825905655538850207 := by rw [pool,s66,w66]; decide
theorem w67 : weight 67 = 34808838084768972989 := by
  have e : weight 67 + weight 55 = 2 * weight 66 := by
    have h := cgU_rec_add (n:=67) (by decide)
    rw [show cgP 67 = 55 by decide] at h
    change cgU 67 + cgU 55 = 2 * cgU 66 at h
    unfold weight
    omega
  rw [w55,w66] at e
  omega
theorem s68 : pool 68 = 69634743740307823196 := by rw [pool,s67,w67]; decide
theorem w68 : weight 68 = 69609150779858758781 := by
  have e : weight 68 + weight 55 = 2 * weight 67 := by
    have h := cgU_rec_add (n:=68) (by decide)
    rw [show cgP 68 = 55 by decide] at h
    change cgU 68 + cgU 55 = 2 * cgU 67 at h
    unfold weight
    omega
  rw [w55,w67] at e
  omega
theorem s69 : pool 69 = 139243894520166581977 := by rw [pool,s68,w68]; decide
theorem w69 : weight 69 = 139201259151163771346 := by
  have e : weight 69 + weight 56 = 2 * weight 68 := by
    have h := cgU_rec_add (n:=69) (by decide)
    rw [show cgP 69 = 56 by decide] at h
    change cgU 69 + cgU 56 = 2 * cgU 68 at h
    unfold weight
    omega
  rw [w56,w68] at e
  omega
theorem s70 : pool 70 = 278445153671330353323 := by rw [pool,s69,w69]; decide
end Seventh
