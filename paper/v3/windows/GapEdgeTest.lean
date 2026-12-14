import GapSpectrum
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

private theorem mx {x y : Int} (n : Nat) (le : x≤y) : (n:Int)*x ≤ (n:Int)*y :=
  Int.mul_le_mul_of_nonneg_left le (Int.ofNat_nonneg n)

/-- Initial strict positivity at the fourth triangular number. -/
theorem ten_test {a b c d e f g h i j k l m : Int}
    (goal : a=50 ∨ a= -50) (bias : a-b-c= -6)
    (a1 : UnitStep (a-2*b+d+e)) (a2 : b-2*c+f=0)
    (a3 : UnitStep (c-2*d+g+h))
    (a4 : UnitStep (d-2*e+i)) (a5 : UnitStep (e-2*f+j))
    (a6 : UnitStep (f-2*g+k+l)) (a7 : UnitStep (g-2*h+m))
    (a8 : h≤2*i) (a9 : i≤2*j) (a11 : k≤2*l) (a12 : l≤2*m) : 1≤j := by
  have lin := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (mx 181 a1.1) (mx 160 a3.1)) (mx 139 a4.1)) (mx 97 a5.1)) (mx 20 a6.1)) (mx 120 a7.2)) (mx 400 a8)) (mx 939 a9)) (mx 20 a11)) (mx 60 a12))
  clear a1 a3 a4 a5 a6 a7 a8 a9 a11 a12
  omega

/-- Two full rows at the lower edge. The first sign requires one
additional unit at slot 11. All bounds below are integer certificates. -/
theorem edge_test {a b c d e f g h i j k l m : Int}
    (goal : a=50 ∨ a= -50) (bias : a-b-c= -6)
    (a1 : UnitStep (a-2*b+d+e)) (a2 : b-2*c+f=0)
    (a3 : UnitStep (c-2*d+g+h))
    (a4 : UnitStep (d-2*e+i)) (a5 : UnitStep (e-2*f+j))
    (a6 : UnitStep (f-2*g+k+l)) (a7 : UnitStep (g-2*h+m))
    (a8 : h+1≤2*i) (a9 : i+1≤2*j) (a10 : j+3≤2*k) (a11 : k+1≤2*l)
    (p11 : 2≤k) (p12 : 2≤l) (p13 : 2≤m) (edge : a=50 ∨ 3≤k) : False := by
  have b1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (mx 152 a1.2) (mx 99 a3.2)) (mx 46 a4.2)) (mx 60 a5.1)) (mx 80 a6.2)) (mx 61 a7.2)) (mx 23 a8)) (mx 60 a10)) (mx 40 a11)) (mx 61 p13))
  have b2 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (mx 4 a1.1) (mx 1 a3.1)) (mx 2 a4.2)) (mx 8 a5.2)) (mx 1 a7.2)) (mx 3 a8)) (mx 4 a9)) (mx 1 p13))
  have j1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (mx 1 a6.2) (mx 2 a7.2)) (mx 4 a8)) (mx 8 a9)) (mx 1 p11)) (mx 1 p12)) (mx 2 p13))
  have j2 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (mx 8 a1.1) (mx 8 a4.2)) (mx 24 a5.2)) (mx 1 a6.2)) (mx 2 a7.2)) (mx 4 a8)) (mx 1 p11)) (mx 1 p12)) (mx 2 p13))
  have j3 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (mx 8 a1.1) (mx 1 a3.1)) (mx 6 a4.2)) (mx 20 a5.2)) (mx 1 a7.2)) (mx 3 a8)) (mx 1 p13))
  rcases goal with rfl | rfl
  · clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have val : b=36 := by clear j1 j2 j3; omega
    omega
  · have val : b= -29 := by clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 j1 j2 j3; omega
    have pp : 3≤k := by omega
    have h1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (mx 1 a6.2) (mx 2 a7.2)) (mx 4 a8)) (mx 8 a9)) (mx 1 pp)) (mx 1 p12)) (mx 2 p13))
    have h2 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (mx 8 a1.1) (mx 8 a4.2)) (mx 24 a5.2)) (mx 1 a6.2)) (mx 2 a7.2)) (mx 4 a8)) (mx 1 pp)) (mx 1 p12)) (mx 2 p13))
    clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11
    omega

#print axioms ten_test
#print axioms edge_test
end CGGap
