import Claim3
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

def Band (m : Int) : Prop := -4 ≤ m ∧ m ≤ 4 ∧ ∃ z : Int, m = 2*z

def UnitStep (x : Int) := -1 ≤ x ∧ x ≤ 1

private theorem times {x y : Int} (n : Nat) (le : x≤y) : (n:Int)*x ≤ (n:Int)*y :=
  Int.mul_le_mul_of_nonneg_left le (Int.ofNat_nonneg n)

set_option maxHeartbeats 1500000 in
theorem low_test {a b c d e f g h i j k l m : Int}
    (goal : a=50 ∨ a= -50) (bias : Band (a-b-c))
    (a1 : UnitStep (a-2*b+d+e)) (a2 : b-2*c+f=0)
    (a3 : UnitStep (c-2*d+g+h))
    (a4 : UnitStep (d-2*e+i)) (a5 : UnitStep (e-2*f+j))
    (a6 : UnitStep (f-2*g+k+l)) (a7 : UnitStep (g-2*h+m))
    (a8 : h≤2*i) (a9 : i≤2*j) (a10 : j+1≤2*k) (a11 : k≤2*l) (a12 : l≤2*m) :
    False := by
  unfold UnitStep at *
  obtain ⟨bh,bl,z,bz⟩ := bias
  have loDiff : 681*a-1930 ≤ 2284*(b-c) := by
    have lin := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (times 283 a5.1) (times 681 a1.2)) (times 440 a3.2)) (times 199 a4.2)) (times 356 a6.2)) (times 272 a7.2)) (times 104 a8)) (times 9 a9)) (times 301 a10)) (times 246 a11)) (times 136 a12))
    clear goal bl bz bh a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    omega
  have hiDiff : -589*a-2314 ≤ 1975*(c-b) := by
    have lin := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (times 288 a1.1) (times 80 a3.1)) (times 10 a6.1)) (times 128 a4.2)) (times 544 a5.2)) (times 60 a7.2)) (times 200 a8)) (times 272 a9)) (times 10 a11)) (times 30 a12)) (times 301 bh))
    clear goal bl bz bh a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 loDiff
    omega
  have loJ : -41*a+139*(b-c)-130 ≤ 128*j := by
    have lin := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (times 32 a1.1) (times 16 a3.1)) (times 2 a6.1)) (times 32 a5.2)) (times 12 a7.2)) (times 40 a8)) (times 80 a9)) (times 2 a11)) (times 6 a12)) (times 9 bh))
    clear goal bl bz bh a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 loDiff hiDiff
    omega
  have loJ2 : -55*a+188*(b-c)-161 ≤ 301*j := by
    have lin := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (times 55 a1.1) (times 32 a3.1)) (times 9 a4.1)) (times 4 a6.1)) (times 37 a5.2)) (times 24 a7.2)) (times 80 a8)) (times 169 a9)) (times 4 a11)) (times 12 a12))
    clear goal bl bz bh a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 loDiff hiDiff loJ
    omega
  have hiJ : -281*a+939*(b-c)-1170 ≤ 272*(-j) := by
    have lin := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (times 112 a1.1) (times 16 a3.1)) (times 2 a6.1)) (times 80 a4.2)) (times 272 a5.2)) (times 12 a7.2)) (times 40 a8)) (times 2 a11)) (times 6 a12)) (times 169 bh))
    clear goal bl bz bh a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 loDiff hiDiff loJ loJ2
    omega
  have loG : -7*a+24*(b-c)-13*j-17 ≤ 4*g := by
    have lin := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (times 7 a1.1) (times 4 a3.1)) (times 1 a4.1)) (times 5 a5.2)) (times 4 a8)) (times 9 a9))
    clear goal bl bz bh a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 loDiff hiDiff loJ loJ2 hiJ
    omega
  have hiG : -a+3*(b-c)-96*j-18 ≤ 16*(-g) := by
    have lin := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (times 2 a6.1) (times 12 a7.2)) (times 24 a8)) (times 48 a9)) (times 2 a11)) (times 6 a12)) (times 1 bh))
    clear goal bl bz bh a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 loDiff hiDiff loJ loJ2 hiJ loG
    omega
  have finish : b-c= -14 → a= -50 → j=0 → g=0 → False := by
    intro eq ha hj hg
    clear loDiff hiDiff loJ loJ2 hiJ loG hiG
    have lb : -30 ≤ b := by
      have lin := Int.add_le_add (Int.add_le_add (times 4 a1.1) a3.1) (Int.add_le_add (times 2 a4.2) (Int.add_le_add (times 8 a5.2) a8))
      clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 goal bl bh bz
      omega
    have hb : b= -30 := by omega
    omega
  clear a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  rcases goal with rfl|rfl
  · have dif : b-c=16 := by clear loJ loJ2 hiJ loG hiG; omega
    omega
  · have dif : b-c= -14 := by clear loJ loJ2 hiJ loG hiG; omega
    have zj : j=0 := by clear loG hiG; omega
    exact finish dif rfl zj (by omega)
#print axioms low_test
end CGGap
