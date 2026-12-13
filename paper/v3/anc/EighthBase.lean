import SeventhWindow
namespace Eighth
open Sixth Early GapRollback JungPersistence JungEntry ConwayGuy
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-- Uniform assembly: the original pair has the same total; only the three
    individual signed-difference exclusions need certificates. -/
theorem close_offset {m n : Nat} (hn : 3≤n) (hu : 2≤cgU n)
    (hd0 : 2≤delta m) (hd1 : delta m≤cgU n)
    (xTest : Seventh.Checks n ((cgU n-delta m : Nat) : Int))
    (yTest : Seventh.Checks n (y n m))
    (dTest : Seventh.Checks n ((y n m - (cgU n-delta m) : Nat) : Int)) :
    (sums (replacement m n)).Nodup := by
  have a : cgU n-delta m < y n m := by unfold y; omega
  have total : cgU n-delta m + y n m = cgU n+(cgU n-2) := by unfold y; omega
  have t := FixedTotal.three_tests (Early.original n hn) total (Nat.ne_of_lt a)
  apply t.mpr
  refine ⟨Seventh.checks_sound xTest, Seventh.checks_sound yTest, ?_⟩
  rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt a), Nat.zero_add]
  exact Seventh.checks_sound dTest

theorem delta8 : delta 8 = 17408681737224080069 := by
  unfold delta
  rw [show K 8 = 66 by decide]
  have h := Seventh.w66
  unfold weight at h
  omega

theorem xy_values {n : Nat} (lo : 69≤n) :
    ((cgU n-delta 8 : Nat) : Int) = weight n - 17408681737224080069 ∧
    (y n 8 : Int) = weight n + 17408681737224080067 := by
  have upper := cgU_mono lo
  have a := Seventh.w69
  unfold weight at *
  unfold y
  rw [delta8]
  omega

theorem close_window {n : Nat} (lo : 69≤n)
    (xTest : Seventh.Checks n (weight n - 17408681737224080069))
    (yTest : Seventh.Checks n (weight n + 17408681737224080067))
    (dTest : Seventh.Checks n 34817363474448160136) :
    (sums (replacement 8 n)).Nodup := by
  have xy := xy_values lo
  have upper := cgU_mono lo
  have h := Seventh.w69
  unfold weight at h
  apply close_offset (by omega) (by omega) (by rw [delta8]; decide) (by rw [delta8]; omega)
  · rw [xy.1]; exact xTest
  · rw [xy.2]; exact yTest
  · have e : ((y n 8 - (cgU n-delta 8) : Nat) : Int) = 34817363474448160136 := by omega
    rw [e]
    exact dTest

#print axioms close_offset
#print axioms close_window
open Seventh
theorem w70 : weight 70 = 278368441856024678438 := by
  have e : weight 70 + weight 57 = 2 * weight 69 := by
    have h := cgU_rec_add (n:=70) (by decide)
    rw [show cgP 70 = 57 by decide] at h
    change cgU 70 + cgU 57 = 2 * cgU 69 at h
    unfold weight
    omega
  rw [w57,w69] at e
  omega
theorem s71 : pool 71 = 556813595527355031761 := by rw [pool,s70,w70]; decide
theorem w71 : weight 71 = 556668747544540611108 := by
  have e : weight 71 + weight 58 = 2 * weight 70 := by
    have h := cgU_rec_add (n:=71) (by decide)
    rw [show cgP 71 = 58 by decide] at h
    change cgU 71 + cgU 58 = 2 * cgU 70 at h
    unfold weight
    omega
  rw [w58,w70] at e
  omega
theorem s72 : pool 72 = 1113482343071895642869 := by rw [pool,s71,w71]; decide
theorem w72 : weight 72 = 1113201256187745422544 := by
  have e : weight 72 + weight 59 = 2 * weight 71 := by
    have h := cgU_rec_add (n:=72) (by decide)
    rw [show cgP 72 = 59 by decide] at h
    change cgU 72 + cgU 59 = 2 * cgU 71 at h
    unfold weight
    omega
  rw [w59,w71] at e
  omega
theorem s73 : pool 73 = 2226683599259641065413 := by rw [pool,s72,w72]; decide
theorem w73 : weight 73 = 2226130101407223761892 := by
  have e : weight 73 + weight 60 = 2 * weight 72 := by
    have h := cgU_rec_add (n:=73) (by decide)
    rw [show cgP 73 = 60 by decide] at h
    change cgU 73 + cgU 60 = 2 * cgU 72 at h
    unfold weight
    omega
  rw [w60,w72] at e
  omega
theorem s74 : pool 74 = 4452813700666864827305 := by rw [pool,s73,w73]; decide
theorem w74 : weight 74 = 4451715514480870334180 := by
  have e : weight 74 + weight 61 = 2 * weight 73 := by
    have h := cgU_rec_add (n:=74) (by decide)
    rw [show cgP 74 = 61 by decide] at h
    change cgU 74 + cgU 61 = 2 * cgU 73 at h
    unfold weight
    omega
  rw [w61,w73] at e
  omega
theorem s75 : pool 75 = 8904529215147735161485 := by rw [pool,s74,w74]; decide
theorem w75 : weight 75 = 8902341919368926960660 := by
  have e : weight 75 + weight 62 = 2 * weight 74 := by
    have h := cgU_rec_add (n:=75) (by decide)
    rw [show cgP 75 = 62 by decide] at h
    change cgU 75 + cgU 62 = 2 * cgU 74 at h
    unfold weight
    omega
  rw [w62,w74] at e
  omega
theorem s76 : pool 76 = 17806871134516662122145 := by rw [pool,s75,w75]; decide
theorem w76 : weight 76 = 17802506153438022412340 := by
  have e : weight 76 + weight 63 = 2 * weight 75 := by
    have h := cgU_rec_add (n:=76) (by decide)
    rw [show cgP 76 = 63 by decide] at h
    change cgU 76 + cgU 63 = 2 * cgU 75 at h
    unfold weight
    omega
  rw [w63,w75] at e
  omega
theorem s77 : pool 77 = 35609377287954684534485 := by rw [pool,s76,w76]; decide
theorem w77 : weight 77 = 35600658003522723949543 := by
  have e : weight 77 + weight 64 = 2 * weight 76 := by
    have h := cgU_rec_add (n:=77) (by decide)
    rw [show cgP 77 = 64 by decide] at h
    change cgU 77 + cgU 64 = 2 * cgU 76 at h
    unfold weight
    omega
  rw [w64,w76] at e
  omega
theorem s78 : pool 78 = 71210035291477408484028 := by rw [pool,s77,w77]; decide
theorem w78 : weight 78 = 71192609533782031405771 := by
  have e : weight 78 + weight 65 = 2 * weight 77 := by
    have h := cgU_rec_add (n:=78) (by decide)
    rw [show cgP 78 = 65 by decide] at h
    change cgU 78 + cgU 65 = 2 * cgU 77 at h
    unfold weight
    omega
  rw [w65,w77] at e
  omega
theorem s79 : pool 79 = 142402644825259439889799 := by rw [pool,s78,w78]; decide
theorem w79 : weight 79 = 142367810385826838731449 := by
  have e : weight 79 + weight 66 = 2 * weight 78 := by
    have h := cgU_rec_add (n:=79) (by decide)
    rw [show cgP 79 = 66 by decide] at h
    change cgU 79 + cgU 66 = 2 * cgU 78 at h
    unfold weight
    omega
  rw [w66,w78] at e
  omega
theorem s80 : pool 80 = 284770455211086278621248 := by rw [pool,s79,w79]; decide
theorem w80 : weight 80 = 284718212089916453382805 := by
  have e : weight 80 + weight 66 = 2 * weight 79 := by
    have h := cgU_rec_add (n:=80) (by decide)
    rw [show cgP 80 = 66 by decide] at h
    change cgU 80 + cgU 66 = 2 * cgU 79 at h
    unfold weight
    omega
  rw [w66,w79] at e
  omega
theorem s81 : pool 81 = 569488667301002732004053 := by rw [pool,s80,w80]; decide
theorem w81 : weight 81 = 569401615341748137792621 := by
  have e : weight 81 + weight 67 = 2 * weight 80 := by
    have h := cgU_rec_add (n:=81) (by decide)
    rw [show cgP 81 = 67 by decide] at h
    change cgU 81 + cgU 67 = 2 * cgU 80 at h
    unfold weight
    omega
  rw [w67,w80] at e
  omega
theorem s82 : pool 82 = 1138890282642750869796674 := by rw [pool,s81,w81]; decide
end Eighth
