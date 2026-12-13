import GapRollback
namespace Sixth
open Early GapRollback JungPersistence JungEntry ConwayGuy
set_option maxHeartbeats 2000000
def pool : Nat → Int
| 0 => 0
| j+1 => pool j + weight j

theorem cap {n : Nat} {f : Sign} (h : Small n f) :
    moment f weight n ≤ pool n ∧
    ∀ i, i<n → f i≠1 → moment f weight n + weight i ≤ pool n := by
  induction n with
  | zero => simp [pool,moment]
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (fun i hi => h i (by omega))
    have r := h n (by omega)
    have w : 0 ≤ weight n := by unfold weight; omega
    have t := Int.mul_le_mul_of_nonneg_right r.2 w
    rw [Int.one_mul] at t
    rw [moment,pool]
    refine ⟨by omega,?_⟩
    intro i hi ne
    by_cases e : i=n
    · subst i
      have z := Int.mul_le_mul_of_nonneg_right (show f n ≤ 0 by omega) w
      rw [Int.zero_mul] at z
      omega
    · have := b i (by omega) ne
      omega

def cut (n : Nat) := if n=56 then 38 else if n=57 then 46 else 47
theorem w0 : weight 0 = 0 := rfl
theorem w1 : weight 1 = 1 := rfl
theorem s0 : pool 0 = 0 := rfl
theorem s1 : pool 1 = 0 := by rw [pool,s0,w0]; decide
theorem s2 : pool 2 = 1 := by rw [pool,s1,w1]; decide
theorem w2 : weight 2 = 2 := by
  have e : weight 2 + weight 0 = 2 * weight 1 := by
    have h := cgU_rec_add (n:=2) (by decide)
    rw [show cgP 2 = 0 by decide] at h
    change cgU 2 + cgU 0 = 2 * cgU 1 at h
    unfold weight
    omega
  rw [w0,w1] at e
  omega
theorem s3 : pool 3 = 3 := by rw [pool,s2,w2]; decide
theorem w3 : weight 3 = 4 := by
  have e : weight 3 + weight 0 = 2 * weight 2 := by
    have h := cgU_rec_add (n:=3) (by decide)
    rw [show cgP 3 = 0 by decide] at h
    change cgU 3 + cgU 0 = 2 * cgU 2 at h
    unfold weight
    omega
  rw [w0,w2] at e
  omega
theorem s4 : pool 4 = 7 := by rw [pool,s3,w3]; decide
theorem w4 : weight 4 = 7 := by
  have e : weight 4 + weight 1 = 2 * weight 3 := by
    have h := cgU_rec_add (n:=4) (by decide)
    rw [show cgP 4 = 1 by decide] at h
    change cgU 4 + cgU 1 = 2 * cgU 3 at h
    unfold weight
    omega
  rw [w1,w3] at e
  omega
theorem s5 : pool 5 = 14 := by rw [pool,s4,w4]; decide
theorem w5 : weight 5 = 13 := by
  have e : weight 5 + weight 1 = 2 * weight 4 := by
    have h := cgU_rec_add (n:=5) (by decide)
    rw [show cgP 5 = 1 by decide] at h
    change cgU 5 + cgU 1 = 2 * cgU 4 at h
    unfold weight
    omega
  rw [w1,w4] at e
  omega
theorem s6 : pool 6 = 27 := by rw [pool,s5,w5]; decide
theorem w6 : weight 6 = 24 := by
  have e : weight 6 + weight 2 = 2 * weight 5 := by
    have h := cgU_rec_add (n:=6) (by decide)
    rw [show cgP 6 = 2 by decide] at h
    change cgU 6 + cgU 2 = 2 * cgU 5 at h
    unfold weight
    omega
  rw [w2,w5] at e
  omega
theorem s7 : pool 7 = 51 := by rw [pool,s6,w6]; decide
theorem w7 : weight 7 = 44 := by
  have e : weight 7 + weight 3 = 2 * weight 6 := by
    have h := cgU_rec_add (n:=7) (by decide)
    rw [show cgP 7 = 3 by decide] at h
    change cgU 7 + cgU 3 = 2 * cgU 6 at h
    unfold weight
    omega
  rw [w3,w6] at e
  omega
theorem s8 : pool 8 = 95 := by rw [pool,s7,w7]; decide
theorem w8 : weight 8 = 84 := by
  have e : weight 8 + weight 3 = 2 * weight 7 := by
    have h := cgU_rec_add (n:=8) (by decide)
    rw [show cgP 8 = 3 by decide] at h
    change cgU 8 + cgU 3 = 2 * cgU 7 at h
    unfold weight
    omega
  rw [w3,w7] at e
  omega
theorem s9 : pool 9 = 179 := by rw [pool,s8,w8]; decide
theorem w9 : weight 9 = 161 := by
  have e : weight 9 + weight 4 = 2 * weight 8 := by
    have h := cgU_rec_add (n:=9) (by decide)
    rw [show cgP 9 = 4 by decide] at h
    change cgU 9 + cgU 4 = 2 * cgU 8 at h
    unfold weight
    omega
  rw [w4,w8] at e
  omega
theorem s10 : pool 10 = 340 := by rw [pool,s9,w9]; decide
theorem w10 : weight 10 = 309 := by
  have e : weight 10 + weight 5 = 2 * weight 9 := by
    have h := cgU_rec_add (n:=10) (by decide)
    rw [show cgP 10 = 5 by decide] at h
    change cgU 10 + cgU 5 = 2 * cgU 9 at h
    unfold weight
    omega
  rw [w5,w9] at e
  omega
theorem s11 : pool 11 = 649 := by rw [pool,s10,w10]; decide
theorem w11 : weight 11 = 594 := by
  have e : weight 11 + weight 6 = 2 * weight 10 := by
    have h := cgU_rec_add (n:=11) (by decide)
    rw [show cgP 11 = 6 by decide] at h
    change cgU 11 + cgU 6 = 2 * cgU 10 at h
    unfold weight
    omega
  rw [w6,w10] at e
  omega
theorem s12 : pool 12 = 1243 := by rw [pool,s11,w11]; decide
theorem w12 : weight 12 = 1164 := by
  have e : weight 12 + weight 6 = 2 * weight 11 := by
    have h := cgU_rec_add (n:=12) (by decide)
    rw [show cgP 12 = 6 by decide] at h
    change cgU 12 + cgU 6 = 2 * cgU 11 at h
    unfold weight
    omega
  rw [w6,w11] at e
  omega
theorem s13 : pool 13 = 2407 := by rw [pool,s12,w12]; decide
theorem w13 : weight 13 = 2284 := by
  have e : weight 13 + weight 7 = 2 * weight 12 := by
    have h := cgU_rec_add (n:=13) (by decide)
    rw [show cgP 13 = 7 by decide] at h
    change cgU 13 + cgU 7 = 2 * cgU 12 at h
    unfold weight
    omega
  rw [w7,w12] at e
  omega
theorem s14 : pool 14 = 4691 := by rw [pool,s13,w13]; decide
theorem w14 : weight 14 = 4484 := by
  have e : weight 14 + weight 8 = 2 * weight 13 := by
    have h := cgU_rec_add (n:=14) (by decide)
    rw [show cgP 14 = 8 by decide] at h
    change cgU 14 + cgU 8 = 2 * cgU 13 at h
    unfold weight
    omega
  rw [w8,w13] at e
  omega
theorem s15 : pool 15 = 9175 := by rw [pool,s14,w14]; decide
theorem w15 : weight 15 = 8807 := by
  have e : weight 15 + weight 9 = 2 * weight 14 := by
    have h := cgU_rec_add (n:=15) (by decide)
    rw [show cgP 15 = 9 by decide] at h
    change cgU 15 + cgU 9 = 2 * cgU 14 at h
    unfold weight
    omega
  rw [w9,w14] at e
  omega
theorem s16 : pool 16 = 17982 := by rw [pool,s15,w15]; decide
theorem w16 : weight 16 = 17305 := by
  have e : weight 16 + weight 10 = 2 * weight 15 := by
    have h := cgU_rec_add (n:=16) (by decide)
    rw [show cgP 16 = 10 by decide] at h
    change cgU 16 + cgU 10 = 2 * cgU 15 at h
    unfold weight
    omega
  rw [w10,w15] at e
  omega
theorem s17 : pool 17 = 35287 := by rw [pool,s16,w16]; decide
theorem w17 : weight 17 = 34301 := by
  have e : weight 17 + weight 10 = 2 * weight 16 := by
    have h := cgU_rec_add (n:=17) (by decide)
    rw [show cgP 17 = 10 by decide] at h
    change cgU 17 + cgU 10 = 2 * cgU 16 at h
    unfold weight
    omega
  rw [w10,w16] at e
  omega
theorem s18 : pool 18 = 69588 := by rw [pool,s17,w17]; decide
theorem w18 : weight 18 = 68008 := by
  have e : weight 18 + weight 11 = 2 * weight 17 := by
    have h := cgU_rec_add (n:=18) (by decide)
    rw [show cgP 18 = 11 by decide] at h
    change cgU 18 + cgU 11 = 2 * cgU 17 at h
    unfold weight
    omega
  rw [w11,w17] at e
  omega
theorem s19 : pool 19 = 137596 := by rw [pool,s18,w18]; decide
theorem w19 : weight 19 = 134852 := by
  have e : weight 19 + weight 12 = 2 * weight 18 := by
    have h := cgU_rec_add (n:=19) (by decide)
    rw [show cgP 19 = 12 by decide] at h
    change cgU 19 + cgU 12 = 2 * cgU 18 at h
    unfold weight
    omega
  rw [w12,w18] at e
  omega
theorem s20 : pool 20 = 272448 := by rw [pool,s19,w19]; decide
theorem w20 : weight 20 = 267420 := by
  have e : weight 20 + weight 13 = 2 * weight 19 := by
    have h := cgU_rec_add (n:=20) (by decide)
    rw [show cgP 20 = 13 by decide] at h
    change cgU 20 + cgU 13 = 2 * cgU 19 at h
    unfold weight
    omega
  rw [w13,w19] at e
  omega
theorem s21 : pool 21 = 539868 := by rw [pool,s20,w20]; decide
theorem w21 : weight 21 = 530356 := by
  have e : weight 21 + weight 14 = 2 * weight 20 := by
    have h := cgU_rec_add (n:=21) (by decide)
    rw [show cgP 21 = 14 by decide] at h
    change cgU 21 + cgU 14 = 2 * cgU 20 at h
    unfold weight
    omega
  rw [w14,w20] at e
  omega
theorem s22 : pool 22 = 1070224 := by rw [pool,s21,w21]; decide
theorem w22 : weight 22 = 1051905 := by
  have e : weight 22 + weight 15 = 2 * weight 21 := by
    have h := cgU_rec_add (n:=22) (by decide)
    rw [show cgP 22 = 15 by decide] at h
    change cgU 22 + cgU 15 = 2 * cgU 21 at h
    unfold weight
    omega
  rw [w15,w21] at e
  omega
theorem s23 : pool 23 = 2122129 := by rw [pool,s22,w22]; decide
theorem w23 : weight 23 = 2095003 := by
  have e : weight 23 + weight 15 = 2 * weight 22 := by
    have h := cgU_rec_add (n:=23) (by decide)
    rw [show cgP 23 = 15 by decide] at h
    change cgU 23 + cgU 15 = 2 * cgU 22 at h
    unfold weight
    omega
  rw [w15,w22] at e
  omega
theorem s24 : pool 24 = 4217132 := by rw [pool,s23,w23]; decide
theorem w24 : weight 24 = 4172701 := by
  have e : weight 24 + weight 16 = 2 * weight 23 := by
    have h := cgU_rec_add (n:=24) (by decide)
    rw [show cgP 24 = 16 by decide] at h
    change cgU 24 + cgU 16 = 2 * cgU 23 at h
    unfold weight
    omega
  rw [w16,w23] at e
  omega
theorem s25 : pool 25 = 8389833 := by rw [pool,s24,w24]; decide
theorem w25 : weight 25 = 8311101 := by
  have e : weight 25 + weight 17 = 2 * weight 24 := by
    have h := cgU_rec_add (n:=25) (by decide)
    rw [show cgP 25 = 17 by decide] at h
    change cgU 25 + cgU 17 = 2 * cgU 24 at h
    unfold weight
    omega
  rw [w17,w24] at e
  omega
theorem s26 : pool 26 = 16700934 := by rw [pool,s25,w25]; decide
theorem w26 : weight 26 = 16554194 := by
  have e : weight 26 + weight 18 = 2 * weight 25 := by
    have h := cgU_rec_add (n:=26) (by decide)
    rw [show cgP 26 = 18 by decide] at h
    change cgU 26 + cgU 18 = 2 * cgU 25 at h
    unfold weight
    omega
  rw [w18,w25] at e
  omega
theorem s27 : pool 27 = 33255128 := by rw [pool,s26,w26]; decide
theorem w27 : weight 27 = 32973536 := by
  have e : weight 27 + weight 19 = 2 * weight 26 := by
    have h := cgU_rec_add (n:=27) (by decide)
    rw [show cgP 27 = 19 by decide] at h
    change cgU 27 + cgU 19 = 2 * cgU 26 at h
    unfold weight
    omega
  rw [w19,w26] at e
  omega
theorem s28 : pool 28 = 66228664 := by rw [pool,s27,w27]; decide
theorem w28 : weight 28 = 65679652 := by
  have e : weight 28 + weight 20 = 2 * weight 27 := by
    have h := cgU_rec_add (n:=28) (by decide)
    rw [show cgP 28 = 20 by decide] at h
    change cgU 28 + cgU 20 = 2 * cgU 27 at h
    unfold weight
    omega
  rw [w20,w27] at e
  omega
theorem s29 : pool 29 = 131908316 := by rw [pool,s28,w28]; decide
theorem w29 : weight 29 = 130828948 := by
  have e : weight 29 + weight 21 = 2 * weight 28 := by
    have h := cgU_rec_add (n:=29) (by decide)
    rw [show cgP 29 = 21 by decide] at h
    change cgU 29 + cgU 21 = 2 * cgU 28 at h
    unfold weight
    omega
  rw [w21,w28] at e
  omega
theorem s30 : pool 30 = 262737264 := by rw [pool,s29,w29]; decide
theorem w30 : weight 30 = 261127540 := by
  have e : weight 30 + weight 21 = 2 * weight 29 := by
    have h := cgU_rec_add (n:=30) (by decide)
    rw [show cgP 30 = 21 by decide] at h
    change cgU 30 + cgU 21 = 2 * cgU 29 at h
    unfold weight
    omega
  rw [w21,w29] at e
  omega
theorem s31 : pool 31 = 523864804 := by rw [pool,s30,w30]; decide
theorem w31 : weight 31 = 521203175 := by
  have e : weight 31 + weight 22 = 2 * weight 30 := by
    have h := cgU_rec_add (n:=31) (by decide)
    rw [show cgP 31 = 22 by decide] at h
    change cgU 31 + cgU 22 = 2 * cgU 30 at h
    unfold weight
    omega
  rw [w22,w30] at e
  omega
theorem s32 : pool 32 = 1045067979 := by rw [pool,s31,w31]; decide
theorem w32 : weight 32 = 1040311347 := by
  have e : weight 32 + weight 23 = 2 * weight 31 := by
    have h := cgU_rec_add (n:=32) (by decide)
    rw [show cgP 32 = 23 by decide] at h
    change cgU 32 + cgU 23 = 2 * cgU 31 at h
    unfold weight
    omega
  rw [w23,w31] at e
  omega
theorem s33 : pool 33 = 2085379326 := by rw [pool,s32,w32]; decide
theorem w33 : weight 33 = 2076449993 := by
  have e : weight 33 + weight 24 = 2 * weight 32 := by
    have h := cgU_rec_add (n:=33) (by decide)
    rw [show cgP 33 = 24 by decide] at h
    change cgU 33 + cgU 24 = 2 * cgU 32 at h
    unfold weight
    omega
  rw [w24,w32] at e
  omega
theorem s34 : pool 34 = 4161829319 := by rw [pool,s33,w33]; decide
theorem w34 : weight 34 = 4144588885 := by
  have e : weight 34 + weight 25 = 2 * weight 33 := by
    have h := cgU_rec_add (n:=34) (by decide)
    rw [show cgP 34 = 25 by decide] at h
    change cgU 34 + cgU 25 = 2 * cgU 33 at h
    unfold weight
    omega
  rw [w25,w33] at e
  omega
theorem s35 : pool 35 = 8306418204 := by rw [pool,s34,w34]; decide
theorem w35 : weight 35 = 8272623576 := by
  have e : weight 35 + weight 26 = 2 * weight 34 := by
    have h := cgU_rec_add (n:=35) (by decide)
    rw [show cgP 35 = 26 by decide] at h
    change cgU 35 + cgU 26 = 2 * cgU 34 at h
    unfold weight
    omega
  rw [w26,w34] at e
  omega
theorem s36 : pool 36 = 16579041780 := by rw [pool,s35,w35]; decide
theorem w36 : weight 36 = 16512273616 := by
  have e : weight 36 + weight 27 = 2 * weight 35 := by
    have h := cgU_rec_add (n:=36) (by decide)
    rw [show cgP 36 = 27 by decide] at h
    change cgU 36 + cgU 27 = 2 * cgU 35 at h
    unfold weight
    omega
  rw [w27,w35] at e
  omega
theorem s37 : pool 37 = 33091315396 := by rw [pool,s36,w36]; decide
theorem w37 : weight 37 = 32958867580 := by
  have e : weight 37 + weight 28 = 2 * weight 36 := by
    have h := cgU_rec_add (n:=37) (by decide)
    rw [show cgP 37 = 28 by decide] at h
    change cgU 37 + cgU 28 = 2 * cgU 36 at h
    unfold weight
    omega
  rw [w28,w36] at e
  omega
theorem s38 : pool 38 = 66050182976 := by rw [pool,s37,w37]; decide
theorem w38 : weight 38 = 65852055508 := by
  have e : weight 38 + weight 28 = 2 * weight 37 := by
    have h := cgU_rec_add (n:=38) (by decide)
    rw [show cgP 38 = 28 by decide] at h
    change cgU 38 + cgU 28 = 2 * cgU 37 at h
    unfold weight
    omega
  rw [w28,w37] at e
  omega
theorem s39 : pool 39 = 131902238484 := by rw [pool,s38,w38]; decide
theorem w39 : weight 39 = 131573282068 := by
  have e : weight 39 + weight 29 = 2 * weight 38 := by
    have h := cgU_rec_add (n:=39) (by decide)
    rw [show cgP 39 = 29 by decide] at h
    change cgU 39 + cgU 29 = 2 * cgU 38 at h
    unfold weight
    omega
  rw [w29,w38] at e
  omega
theorem s40 : pool 40 = 263475520552 := by rw [pool,s39,w39]; decide
theorem w40 : weight 40 = 262885436596 := by
  have e : weight 40 + weight 30 = 2 * weight 39 := by
    have h := cgU_rec_add (n:=40) (by decide)
    rw [show cgP 40 = 30 by decide] at h
    change cgU 40 + cgU 30 = 2 * cgU 39 at h
    unfold weight
    omega
  rw [w30,w39] at e
  omega
theorem s41 : pool 41 = 526360957148 := by rw [pool,s40,w40]; decide
theorem w41 : weight 41 = 525249670017 := by
  have e : weight 41 + weight 31 = 2 * weight 40 := by
    have h := cgU_rec_add (n:=41) (by decide)
    rw [show cgP 41 = 31 by decide] at h
    change cgU 41 + cgU 31 = 2 * cgU 40 at h
    unfold weight
    omega
  rw [w31,w40] at e
  omega
theorem s42 : pool 42 = 1051610627165 := by rw [pool,s41,w41]; decide
theorem w42 : weight 42 = 1049459028687 := by
  have e : weight 42 + weight 32 = 2 * weight 41 := by
    have h := cgU_rec_add (n:=42) (by decide)
    rw [show cgP 42 = 32 by decide] at h
    change cgU 42 + cgU 32 = 2 * cgU 41 at h
    unfold weight
    omega
  rw [w32,w41] at e
  omega
theorem s43 : pool 43 = 2101069655852 := by rw [pool,s42,w42]; decide
theorem w43 : weight 43 = 2096841607381 := by
  have e : weight 43 + weight 33 = 2 * weight 42 := by
    have h := cgU_rec_add (n:=43) (by decide)
    rw [show cgP 43 = 33 by decide] at h
    change cgU 43 + cgU 33 = 2 * cgU 42 at h
    unfold weight
    omega
  rw [w33,w42] at e
  omega
theorem s44 : pool 44 = 4197911263233 := by rw [pool,s43,w43]; decide
theorem w44 : weight 44 = 4189538625877 := by
  have e : weight 44 + weight 34 = 2 * weight 43 := by
    have h := cgU_rec_add (n:=44) (by decide)
    rw [show cgP 44 = 34 by decide] at h
    change cgU 44 + cgU 34 = 2 * cgU 43 at h
    unfold weight
    omega
  rw [w34,w43] at e
  omega
theorem s45 : pool 45 = 8387449889110 := by rw [pool,s44,w44]; decide
theorem w45 : weight 45 = 8370804628178 := by
  have e : weight 45 + weight 35 = 2 * weight 44 := by
    have h := cgU_rec_add (n:=45) (by decide)
    rw [show cgP 45 = 35 by decide] at h
    change cgU 45 + cgU 35 = 2 * cgU 44 at h
    unfold weight
    omega
  rw [w35,w44] at e
  omega
theorem s46 : pool 46 = 16758254517288 := by rw [pool,s45,w45]; decide
theorem w46 : weight 46 = 16725096982740 := by
  have e : weight 46 + weight 36 = 2 * weight 45 := by
    have h := cgU_rec_add (n:=46) (by decide)
    rw [show cgP 46 = 36 by decide] at h
    change cgU 46 + cgU 36 = 2 * cgU 45 at h
    unfold weight
    omega
  rw [w36,w45] at e
  omega
theorem s47 : pool 47 = 33483351500028 := by rw [pool,s46,w46]; decide
theorem w47 : weight 47 = 33433681691864 := by
  have e : weight 47 + weight 36 = 2 * weight 46 := by
    have h := cgU_rec_add (n:=47) (by decide)
    rw [show cgP 47 = 36 by decide] at h
    change cgU 47 + cgU 36 = 2 * cgU 46 at h
    unfold weight
    omega
  rw [w36,w46] at e
  omega
theorem s48 : pool 48 = 66917033191892 := by rw [pool,s47,w47]; decide
theorem w48 : weight 48 = 66834404516148 := by
  have e : weight 48 + weight 37 = 2 * weight 47 := by
    have h := cgU_rec_add (n:=48) (by decide)
    rw [show cgP 48 = 37 by decide] at h
    change cgU 48 + cgU 37 = 2 * cgU 47 at h
    unfold weight
    omega
  rw [w37,w47] at e
  omega
theorem s49 : pool 49 = 133751437708040 := by rw [pool,s48,w48]; decide
theorem w49 : weight 49 = 133602956976788 := by
  have e : weight 49 + weight 38 = 2 * weight 48 := by
    have h := cgU_rec_add (n:=49) (by decide)
    rw [show cgP 49 = 38 by decide] at h
    change cgU 49 + cgU 38 = 2 * cgU 48 at h
    unfold weight
    omega
  rw [w38,w48] at e
  omega
theorem s50 : pool 50 = 267354394684828 := by rw [pool,s49,w49]; decide
theorem w50 : weight 50 = 267074340671508 := by
  have e : weight 50 + weight 39 = 2 * weight 49 := by
    have h := cgU_rec_add (n:=50) (by decide)
    rw [show cgP 50 = 39 by decide] at h
    change cgU 50 + cgU 39 = 2 * cgU 49 at h
    unfold weight
    omega
  rw [w39,w49] at e
  omega
theorem s51 : pool 51 = 534428735356336 := by rw [pool,s50,w50]; decide
theorem w51 : weight 51 = 533885795906420 := by
  have e : weight 51 + weight 40 = 2 * weight 50 := by
    have h := cgU_rec_add (n:=51) (by decide)
    rw [show cgP 51 = 40 by decide] at h
    change cgU 51 + cgU 40 = 2 * cgU 50 at h
    unfold weight
    omega
  rw [w40,w50] at e
  omega
theorem s52 : pool 52 = 1068314531262756 := by rw [pool,s51,w51]; decide
theorem w52 : weight 52 = 1067246342142823 := by
  have e : weight 52 + weight 41 = 2 * weight 51 := by
    have h := cgU_rec_add (n:=52) (by decide)
    rw [show cgP 52 = 41 by decide] at h
    change cgU 52 + cgU 41 = 2 * cgU 51 at h
    unfold weight
    omega
  rw [w41,w51] at e
  omega
theorem s53 : pool 53 = 2135560873405579 := by rw [pool,s52,w52]; decide
theorem w53 : weight 53 = 2133443225256959 := by
  have e : weight 53 + weight 42 = 2 * weight 52 := by
    have h := cgU_rec_add (n:=53) (by decide)
    rw [show cgP 53 = 42 by decide] at h
    change cgU 53 + cgU 42 = 2 * cgU 52 at h
    unfold weight
    omega
  rw [w42,w52] at e
  omega
theorem s54 : pool 54 = 4269004098662538 := by rw [pool,s53,w53]; decide
theorem w54 : weight 54 = 4264789608906537 := by
  have e : weight 54 + weight 43 = 2 * weight 53 := by
    have h := cgU_rec_add (n:=54) (by decide)
    rw [show cgP 54 = 43 by decide] at h
    change cgU 54 + cgU 43 = 2 * cgU 53 at h
    unfold weight
    omega
  rw [w43,w53] at e
  omega
theorem s55 : pool 55 = 8533793707569075 := by rw [pool,s54,w54]; decide
theorem w55 : weight 55 = 8525389679187197 := by
  have e : weight 55 + weight 44 = 2 * weight 54 := by
    have h := cgU_rec_add (n:=55) (by decide)
    rw [show cgP 55 = 44 by decide] at h
    change cgU 55 + cgU 44 = 2 * cgU 54 at h
    unfold weight
    omega
  rw [w44,w54] at e
  omega
theorem s56 : pool 56 = 17059183386756272 := by rw [pool,s55,w55]; decide
theorem w56 : weight 56 = 17042408553746216 := by
  have e : weight 56 + weight 45 = 2 * weight 55 := by
    have h := cgU_rec_add (n:=56) (by decide)
    rw [show cgP 56 = 45 by decide] at h
    change cgU 56 + cgU 45 = 2 * cgU 55 at h
    unfold weight
    omega
  rw [w45,w55] at e
  omega
theorem s57 : pool 57 = 34101591940502488 := by rw [pool,s56,w56]; decide
theorem w57 : weight 57 = 34076446302864254 := by
  have e : weight 57 + weight 45 = 2 * weight 56 := by
    have h := cgU_rec_add (n:=57) (by decide)
    rw [show cgP 57 = 45 by decide] at h
    change cgU 57 + cgU 45 = 2 * cgU 56 at h
    unfold weight
    omega
  rw [w45,w56] at e
  omega
theorem s58 : pool 58 = 68178038243366742 := by rw [pool,s57,w57]; decide
theorem w58 : weight 58 = 68136167508745768 := by
  have e : weight 58 + weight 46 = 2 * weight 57 := by
    have h := cgU_rec_add (n:=58) (by decide)
    rw [show cgP 58 = 46 by decide] at h
    change cgU 58 + cgU 46 = 2 * cgU 57 at h
    unfold weight
    omega
  rw [w46,w57] at e
  omega
theorem s59 : pool 59 = 136314205752112510 := by rw [pool,s58,w58]; decide
theorem limits {n : Nat} (lo : 48≤n) (hi : n≤58) :
    pool n < weight n + target 6 + (if n<56 then 0 else weight (cut n)) := by
  unfold target
  rw [show K 6=45 by decide,w45]
  have casesN : n=48 ∨ n=49 ∨ n=50 ∨ n=51 ∨ n=52 ∨ n=53 ∨ n=54 ∨ n=55 ∨ n=56 ∨ n=57 ∨ n=58 := by omega
  rcases casesN with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [s48,w48]; decide
  · rw [s49,w49]; decide
  · rw [s50,w50]; decide
  · rw [s51,w51]; decide
  · rw [s52,w52]; decide
  · rw [s53,w53]; decide
  · rw [s54,w54]; decide
  · rw [s55,w55]; decide
  · rw [s56,w56]; rw [if_neg (by decide),show cut 56=38 by decide,w38]; decide
  · rw [s57,w57]; rw [if_neg (by decide),show cut 57=46 by decide,w46]; decide
  · rw [s58,w58]; rw [if_neg (by decide),show cut 58=47 by decide,w47]; decide

theorem forced {n : Nat} {f : Sign} (lo : 48≤n) (hi : n≤58)
    (g : Gap n (target 6) f) (b : moment f unitWeight n=1) :
    56≤n ∧ ∀ i, cut n ≤ i → i<n → f i=1 := by
  have v := g.2
  rw [expand,b,Int.one_mul] at v
  obtain ⟨a,h⟩ := cap g.1.1
  have l := limits lo hi
  split at l
  · omega
  refine ⟨by omega,?_⟩
  intro i ci il
  have m : weight (cut n) ≤ weight i := Int.ofNat_le.mpr (cgU_mono ci)
  exact Classical.byContradiction fun ne => by have := h i il ne; omega

theorem reverse_witness {n : Nat} {f : Sign} (lo : 57≤n) (hi : n≤58)
    (g : Gap n (target 6) f) (b : moment f unitWeight n=1) :
    Witness n (target 6) f := by
  have h := (forced (by omega) hi g b).2
  have hp : p n = cut n ∧ p n ≠ cgP n ∧ p n<n := by
    rcases (show n=57 ∨ n=58 by omega) with rfl|rfl <;> decide
  refine ⟨by omega,g.1.1,g.1.2.1,g.1.2.2,b,?_,?_,?_⟩
  · have v := g.2
    rw [expand,b,Int.one_mul] at v
    omega
  · rw [if_neg hp.2.1]
    exact h _ (by omega) hp.2.2
  · intro i a z
    exact h i (by omega) z

theorem boundary {f : Sign} (g : Gap 56 (target 6) f)
    (b : moment f unitWeight 56=1) : ¬ Witness 56 (target 6) f := by
  intro w
  have e := w.pivot
  rw [if_pos (show p 56=cgP 56 by decide)] at e
  have := (forced (by decide) (by decide) g b).2 (p 56) (by decide) (by decide)
  omega

#print axioms forced
#print axioms reverse_witness
#print axioms boundary
end Sixth

