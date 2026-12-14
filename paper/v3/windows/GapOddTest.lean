import GapOddSmall
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

/- Fixed-size linear certificates for the four inner odd offsets.
The first letter p/n is the sign of σ, the next one is the sign of δ.
Only the integer inequalities below enter the Lean proof. -/
private theorem scaleBy {x y : Int} (n : Nat) (le : x≤y) : (n:Int)*x ≤ (n:Int)*y :=
  Int.mul_le_mul_of_nonneg_left le (Int.ofNat_nonneg n)

theorem test_pn3_ten {a b c d e f g h i j k l m : Int}
    (eq : a= -50) (bias : a-b-c= -3)
    (a1 : UnitStep (a-2*b+d+e)) (a2 : b-2*c+f=0)
    (a3 : UnitStep (c-2*d+g+h))
    (a4 : UnitStep (d-2*e+i)) (a5 : UnitStep (e-2*f+j))
    (a6 : UnitStep (f-2*g+k+l)) (a7 : UnitStep (g-2*h+m))
    (a8 : h≤2*i) (a9 : i≤2*j) (_a10 : j+1≤2*k)
    (a11 : k≤2*l) (a12 : l≤2*m) (cap : j≤0) : False := by
  have cut0_0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 1 a1.2) (scaleBy 1 a4.1)) (scaleBy 3 a5.1)) (scaleBy 1 a9)) (scaleBy 5 cap))
  have cut0_1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 144 a1.1) (scaleBy 40 a3.1)) (scaleBy 64 a4.2)) (scaleBy 272 a5.2)) (scaleBy 5 a6.1)) (scaleBy 30 a7.2)) (scaleBy 100 a8)) (scaleBy 136 a9)) (scaleBy 5 a11)) (scaleBy 15 a12))
  clear a1 a3 a4 a5 a6 a7 a8 a9 _a10 a11 a12
  omega

theorem test_pn3_eleven {a b c d e f g h i j k l m : Int}
    (eq : a= -50) (bias : a-b-c= -3)
    (a1 : UnitStep (a-2*b+d+e)) (a2 : b-2*c+f=0)
    (a3 : UnitStep (c-2*d+g+h))
    (a4 : UnitStep (d-2*e+i)) (a5 : UnitStep (e-2*f+j))
    (a6 : UnitStep (f-2*g+k+l)) (a7 : UnitStep (g-2*h+m))
    (a8 : h≤2*i) (a9 : i≤2*j) (a10 : j+1≤2*k)
    (a11 : k≤2*l) (a12 : l≤2*m) (minK : 2≤k) : False := by
  have val0 : b= -31 := by
    have cut0_0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 312 a1.2) (scaleBy 200 a3.2)) (scaleBy 88 a4.2)) (scaleBy 136 a5.1)) (scaleBy 161 a6.2)) (scaleBy 122 a7.2)) (scaleBy 44 a8)) (scaleBy 136 a10)) (scaleBy 111 a11)) (scaleBy 61 a12))
    have cut0_1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 16 a1.1) (scaleBy 4 a3.1)) (scaleBy 8 a4.2)) (scaleBy 32 a5.2)) (scaleBy 4 a7.2)) (scaleBy 12 a8)) (scaleBy 16 a9)) (scaleBy 1 a11)) (scaleBy 2 a12)) (scaleBy 1 minK))
    clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    omega
  have val1 : d= -8 := by
    have cut1_0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 4 a3.2) (scaleBy 3 a6.2)) (scaleBy 2 a7.2)) (scaleBy 2 a11)) (scaleBy 1 a12)) (scaleBy 5 minK))
    have cut1_1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 48 a1.2) (scaleBy 4 a3.1)) (scaleBy 24 a4.2)) (scaleBy 4 a7.2)) (scaleBy 12 a8)) (scaleBy 1 a11)) (scaleBy 2 a12)) (scaleBy 1 minK))
    clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    omega
  have cut2_0 := (Int.add_le_add (Int.add_le_add (scaleBy 2 a6.2) (scaleBy 1 a11)) (scaleBy 3 minK))
  have cut2_1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 8 a3.2) (scaleBy 4 a7.2)) (scaleBy 1 a11)) (scaleBy 2 a12)) (scaleBy 1 minK))
  clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  omega

theorem test_pn1 {a b c d e f g h i j k l m : Int}
    (eq : a= -50) (bias : a-b-c= -1)
    (a1 : UnitStep (a-2*b+d+e)) (a2 : b-2*c+f=0)
    (a3 : UnitStep (c-2*d+g+h))
    (a4 : UnitStep (d-2*e+i)) (a5 : UnitStep (e-2*f+j))
    (a6 : UnitStep (f-2*g+k+l)) (a7 : UnitStep (g-2*h+m))
    (a8 : h≤2*i) (a9 : i≤2*j) (a10 : j+3≤2*k)
    (a11 : k+1≤2*l) (a12 : l≤2*m) : False := by
  have val0 : b= -32 := by
    have cut0_0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 312 a1.2) (scaleBy 200 a3.2)) (scaleBy 88 a4.2)) (scaleBy 136 a5.1)) (scaleBy 161 a6.2)) (scaleBy 122 a7.2)) (scaleBy 44 a8)) (scaleBy 136 a10)) (scaleBy 111 a11)) (scaleBy 61 a12))
    have cut0_1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 3 a1.1) (scaleBy 3 a4.2)) (scaleBy 9 a5.2)) (scaleBy 1 a6.2)) (scaleBy 2 a7.2)) (scaleBy 4 a8)) (scaleBy 5 a9)) (scaleBy 1 a10)) (scaleBy 1 a11)) (scaleBy 1 a12))
    clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    omega
  have val1 : d= -9 := by
    have cut1_0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 24 a3.2) (scaleBy 19 a6.2)) (scaleBy 14 a7.2)) (scaleBy 4 a8)) (scaleBy 8 a9)) (scaleBy 16 a10)) (scaleBy 13 a11)) (scaleBy 7 a12))
    have cut1_1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 30 a1.2) (scaleBy 15 a4.2)) (scaleBy 2 a6.2)) (scaleBy 4 a7.2)) (scaleBy 8 a8)) (scaleBy 1 a9)) (scaleBy 2 a10)) (scaleBy 2 a11)) (scaleBy 2 a12))
    clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    omega
  have val2 : g= 0 := by
    have cut2_0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 21 a6.2) (scaleBy 2 a7.2)) (scaleBy 4 a8)) (scaleBy 8 a9)) (scaleBy 16 a10)) (scaleBy 11 a11)) (scaleBy 1 a12))
    have cut2_1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 63 a3.2) (scaleBy 32 a7.2)) (scaleBy 1 a8)) (scaleBy 2 a9)) (scaleBy 4 a10)) (scaleBy 8 a11)) (scaleBy 16 a12))
    clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    omega
  have cut3_0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 4 a7.2) (scaleBy 8 a8)) (scaleBy 16 a9)) (scaleBy 32 a10)) (scaleBy 1 a11)) (scaleBy 2 a12))
  have cut3_1 := (Int.add_le_add (scaleBy 2 a6.2) (scaleBy 1 a11))
  clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  omega

theorem test_pp1 {a b c d e f g h i j k l m : Int}
    (eq : a= -50) (bias : a-b-c= 1)
    (a1 : UnitStep (a-2*b+d+e)) (a2 : b-2*c+f=0)
    (a3 : UnitStep (c-2*d+g+h))
    (a4 : UnitStep (d-2*e+i)) (a5 : UnitStep (e-2*f+j))
    (a6 : UnitStep (f-2*g+k+l)) (a7 : UnitStep (g-2*h+m))
    (a8 : h≤2*i) (a9 : i≤2*j) (a10 : j+3≤2*k)
    (a11 : k≤2*l) (a12 : l≤2*m) : False := by
  have val0 : b= -33 := by
    have cut0_0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 312 a1.2) (scaleBy 200 a3.2)) (scaleBy 88 a4.2)) (scaleBy 136 a5.1)) (scaleBy 161 a6.2)) (scaleBy 122 a7.2)) (scaleBy 44 a8)) (scaleBy 136 a10)) (scaleBy 111 a11)) (scaleBy 61 a12))
    have cut0_1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 3 a1.1) (scaleBy 3 a4.2)) (scaleBy 9 a5.2)) (scaleBy 1 a6.2)) (scaleBy 2 a7.2)) (scaleBy 4 a8)) (scaleBy 5 a9)) (scaleBy 1 a10)) (scaleBy 1 a11)) (scaleBy 1 a12))
    clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    omega
  have val1 : j= 0 := by
    have cut1_0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 1 a6.2) (scaleBy 2 a7.2)) (scaleBy 4 a8)) (scaleBy 8 a9)) (scaleBy 1 a10)) (scaleBy 1 a11)) (scaleBy 1 a12))
    have cut1_1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 8 a3.2) (scaleBy 16 a4.2)) (scaleBy 32 a5.2)) (scaleBy 8 a6.2)) (scaleBy 8 a7.2)) (scaleBy 8 a8)) (scaleBy 7 a10)) (scaleBy 6 a11)) (scaleBy 4 a12))
    clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    omega
  have val2 : d= -10 := by
    have cut2_0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 8 a3.2) (scaleBy 6 a6.2)) (scaleBy 4 a7.2)) (scaleBy 5 a10)) (scaleBy 4 a11)) (scaleBy 2 a12))
    have cut2_1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 16 a1.2) (scaleBy 8 a4.2)) (scaleBy 1 a6.2)) (scaleBy 2 a7.2)) (scaleBy 4 a8)) (scaleBy 1 a10)) (scaleBy 1 a11)) (scaleBy 1 a12))
    clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    omega
  have cut3_0 := (Int.add_le_add (Int.add_le_add (scaleBy 4 a6.2) (scaleBy 3 a10)) (scaleBy 2 a11))
  have cut3_1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 16 a3.2) (scaleBy 8 a7.2)) (scaleBy 1 a10)) (scaleBy 2 a11)) (scaleBy 4 a12))
  clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  omega

theorem test_pp3 {a b c d e f g h i j k l m : Int}
    (eq : a= -50) (bias : a-b-c= 3)
    (a1 : UnitStep (a-2*b+d+e)) (a2 : b-2*c+f=0)
    (a3 : UnitStep (c-2*d+g+h))
    (a4 : UnitStep (d-2*e+i)) (a5 : UnitStep (e-2*f+j))
    (a6 : UnitStep (f-2*g+k+l)) (a7 : UnitStep (g-2*h+m))
    (a8 : h≤2*i) (a9 : i≤2*j) (a10 : j+1≤2*k)
    (a11 : k≤2*l) (a12 : l≤2*m) : False := by
  have val0 : b= -34 := by
    have cut0_0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 312 a1.2) (scaleBy 200 a3.2)) (scaleBy 88 a4.2)) (scaleBy 136 a5.1)) (scaleBy 161 a6.2)) (scaleBy 122 a7.2)) (scaleBy 44 a8)) (scaleBy 136 a10)) (scaleBy 111 a11)) (scaleBy 61 a12))
    have cut0_1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 3 a1.1) (scaleBy 3 a4.2)) (scaleBy 9 a5.2)) (scaleBy 1 a6.2)) (scaleBy 2 a7.2)) (scaleBy 4 a8)) (scaleBy 5 a9)) (scaleBy 1 a10)) (scaleBy 1 a11)) (scaleBy 1 a12))
    clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    omega
  have cut1_0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 1 a6.2) (scaleBy 2 a7.2)) (scaleBy 4 a8)) (scaleBy 8 a9)) (scaleBy 1 a10)) (scaleBy 1 a11)) (scaleBy 1 a12))
  have cut1_1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 8 a3.2) (scaleBy 16 a4.2)) (scaleBy 32 a5.2)) (scaleBy 8 a6.2)) (scaleBy 8 a7.2)) (scaleBy 8 a8)) (scaleBy 7 a10)) (scaleBy 6 a11)) (scaleBy 4 a12))
  clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  omega

theorem test_nn3 {a b c d e f g h i j k l m : Int}
    (eq : a= 50) (bias : a-b-c= -3)
    (a1 : UnitStep (a-2*b+d+e)) (a2 : b-2*c+f=0)
    (a3 : UnitStep (c-2*d+g+h))
    (a4 : UnitStep (d-2*e+i)) (a5 : UnitStep (e-2*f+j))
    (a6 : UnitStep (f-2*g+k+l)) (a7 : UnitStep (g-2*h+m))
    (a8 : h≤2*i) (a9 : i≤2*j) (a10 : j+3≤2*k)
    (a11 : k+1≤2*l) (a12 : l+1≤2*m) : False := by
  have val0 : b= 34 := by
    have cut0_0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 312 a1.2) (scaleBy 200 a3.2)) (scaleBy 88 a4.2)) (scaleBy 136 a5.1)) (scaleBy 161 a6.2)) (scaleBy 122 a7.2)) (scaleBy 44 a8)) (scaleBy 136 a10)) (scaleBy 111 a11)) (scaleBy 61 a12))
    have cut0_1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 159 a1.1) (scaleBy 40 a3.1)) (scaleBy 79 a4.2)) (scaleBy 317 a5.2)) (scaleBy 40 a7.2)) (scaleBy 120 a8)) (scaleBy 161 a9)) (scaleBy 5 a10)) (scaleBy 10 a11)) (scaleBy 20 a12))
    clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    omega
  have val1 : d= 12 := by
    have cut1_0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 32 a3.2) (scaleBy 5 a4.1)) (scaleBy 10 a5.1)) (scaleBy 24 a6.2)) (scaleBy 16 a7.2)) (scaleBy 5 a9)) (scaleBy 20 a10)) (scaleBy 16 a11)) (scaleBy 8 a12))
    have cut1_1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 97 a1.2) (scaleBy 8 a3.1)) (scaleBy 48 a4.2)) (scaleBy 1 a5.1)) (scaleBy 8 a7.2)) (scaleBy 24 a8)) (scaleBy 1 a10)) (scaleBy 2 a11)) (scaleBy 4 a12))
    clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    omega
  have cut2_0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 21 a6.2) (scaleBy 2 a7.2)) (scaleBy 4 a8)) (scaleBy 8 a9)) (scaleBy 16 a10)) (scaleBy 11 a11)) (scaleBy 1 a12))
  have cut2_1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 63 a3.2) (scaleBy 32 a7.2)) (scaleBy 1 a8)) (scaleBy 2 a9)) (scaleBy 4 a10)) (scaleBy 8 a11)) (scaleBy 16 a12))
  clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  omega

theorem test_nn1 {a b c d e f g h i j k l m : Int}
    (eq : a= 50) (bias : a-b-c= -1)
    (a1 : UnitStep (a-2*b+d+e)) (a2 : b-2*c+f=0)
    (a3 : UnitStep (c-2*d+g+h))
    (a4 : UnitStep (d-2*e+i)) (a5 : UnitStep (e-2*f+j))
    (a6 : UnitStep (f-2*g+k+l)) (a7 : UnitStep (g-2*h+m))
    (a8 : h+1≤2*i) (a9 : i+1≤2*j) (a10 : j+3≤2*k)
    (a11 : k+1≤2*l) (a12 : l+1≤2*m) : False := by
  have val0 : b= 33 := by
    have cut0_0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 480 a1.2) (scaleBy 360 a3.2)) (scaleBy 240 a4.2)) (scaleBy 317 a6.2)) (scaleBy 274 a7.2)) (scaleBy 188 a8)) (scaleBy 136 a9)) (scaleBy 272 a10)) (scaleBy 227 a11)) (scaleBy 137 a12))
    have cut0_1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 40 a3.2) (scaleBy 80 a4.2)) (scaleBy 160 a5.2)) (scaleBy 53 a6.2)) (scaleBy 66 a7.2)) (scaleBy 92 a8)) (scaleBy 104 a9)) (scaleBy 48 a10)) (scaleBy 43 a11)) (scaleBy 33 a12))
    clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    omega
  have cut1_0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 1 a6.2) (scaleBy 2 a7.2)) (scaleBy 4 a8)) (scaleBy 8 a9)) (scaleBy 1 a10)) (scaleBy 1 a11)) (scaleBy 1 a12))
  have cut1_1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 8 a3.2) (scaleBy 16 a4.2)) (scaleBy 32 a5.2)) (scaleBy 8 a6.2)) (scaleBy 8 a7.2)) (scaleBy 8 a8)) (scaleBy 7 a10)) (scaleBy 6 a11)) (scaleBy 4 a12))
  clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  omega

theorem test_np1 {a b c d e f g h i j k l m : Int}
    (eq : a= 50) (bias : a-b-c= 1)
    (a1 : UnitStep (a-2*b+d+e)) (a2 : b-2*c+f=0)
    (a3 : UnitStep (c-2*d+g+h))
    (a4 : UnitStep (d-2*e+i)) (a5 : UnitStep (e-2*f+j))
    (a6 : UnitStep (f-2*g+k+l)) (a7 : UnitStep (g-2*h+m))
    (a8 : h≤2*i) (a9 : i≤2*j) (a10 : j+1≤2*k)
    (a11 : k≤2*l) (a12 : l≤2*m) : False := by
  have val0 : b= 32 := by
    have cut0_0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 312 a1.2) (scaleBy 200 a3.2)) (scaleBy 88 a4.2)) (scaleBy 136 a5.1)) (scaleBy 161 a6.2)) (scaleBy 122 a7.2)) (scaleBy 44 a8)) (scaleBy 136 a10)) (scaleBy 111 a11)) (scaleBy 61 a12))
    have cut0_1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 159 a1.1) (scaleBy 40 a3.1)) (scaleBy 79 a4.2)) (scaleBy 317 a5.2)) (scaleBy 40 a7.2)) (scaleBy 120 a8)) (scaleBy 161 a9)) (scaleBy 5 a10)) (scaleBy 10 a11)) (scaleBy 20 a12))
    clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    omega
  have val1 : j= 0 := by
    have cut1_0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 1 a6.2) (scaleBy 2 a7.2)) (scaleBy 4 a8)) (scaleBy 8 a9)) (scaleBy 1 a10)) (scaleBy 1 a11)) (scaleBy 1 a12))
    have cut1_1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 8 a1.1) (scaleBy 8 a4.2)) (scaleBy 24 a5.2)) (scaleBy 1 a6.2)) (scaleBy 2 a7.2)) (scaleBy 4 a8)) (scaleBy 1 a10)) (scaleBy 1 a11)) (scaleBy 1 a12))
    clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    omega
  have val2 : d= 9 := by
    have cut2_0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 8 a3.2) (scaleBy 6 a6.2)) (scaleBy 4 a7.2)) (scaleBy 5 a10)) (scaleBy 4 a11)) (scaleBy 2 a12))
    have cut2_1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 8 a3.1) (scaleBy 8 a7.2)) (scaleBy 24 a8)) (scaleBy 48 a9)) (scaleBy 1 a10)) (scaleBy 2 a11)) (scaleBy 4 a12))
    clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    omega
  have cut3_0 := (Int.add_le_add (Int.add_le_add (scaleBy 4 a6.2) (scaleBy 3 a10)) (scaleBy 2 a11))
  have cut3_1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 8 a7.2) (scaleBy 16 a8)) (scaleBy 32 a9)) (scaleBy 1 a10)) (scaleBy 2 a11)) (scaleBy 4 a12))
  clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  omega

theorem test_np3 {a b c d e f g h i j k l m : Int}
    (eq : a= 50) (bias : a-b-c= 3)
    (a1 : UnitStep (a-2*b+d+e)) (a2 : b-2*c+f=0)
    (a3 : UnitStep (c-2*d+g+h))
    (a4 : UnitStep (d-2*e+i)) (a5 : UnitStep (e-2*f+j))
    (a6 : UnitStep (f-2*g+k+l)) (a7 : UnitStep (g-2*h+m))
    (a8 : h≤2*i) (a9 : i≤2*j) (a10 : j+1≤2*k)
    (a11 : k≤2*l) (a12 : l≤2*m) : False := by
  have cut0_0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 312 a1.2) (scaleBy 200 a3.2)) (scaleBy 88 a4.2)) (scaleBy 136 a5.1)) (scaleBy 161 a6.2)) (scaleBy 122 a7.2)) (scaleBy 44 a8)) (scaleBy 136 a10)) (scaleBy 111 a11)) (scaleBy 61 a12))
  have cut0_1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 3 a1.1) (scaleBy 3 a4.2)) (scaleBy 9 a5.2)) (scaleBy 1 a6.2)) (scaleBy 2 a7.2)) (scaleBy 4 a8)) (scaleBy 5 a9)) (scaleBy 1 a10)) (scaleBy 1 a11)) (scaleBy 1 a12))
  clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  omega

theorem test_nn1_ten {a b c d e f g h i j k l m : Int}
    (eq : a=50) (bias : a-b-c= -1)
    (a1 : UnitStep (a-2*b+d+e)) (a2 : b-2*c+f=0)
    (a3 : UnitStep (c-2*d+g+h))
    (a4 : UnitStep (d-2*e+i)) (_a5 : UnitStep (e-2*f+j))
    (a6 : UnitStep (f-2*g+k+l)) (a7 : UnitStep (g-2*h+m))
    (a8 : h≤2*i) (a9 : i≤2*j) (a10 : j+1≤2*k)
    (a11 : k≤2*l) (a12 : l≤2*m) : 1≤j := by
  have lin := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaleBy 96 a1.1) (scaleBy 72 a3.1)) (scaleBy 48 a4.1)) (scaleBy 88 a6.2)) (scaleBy 248 a7.2)) (scaleBy 568 a8)) (scaleBy 1184 a9)) (scaleBy 97 a10)) (scaleBy 106 a11)) (scaleBy 124 a12))
  clear a1 a3 a4 _a5 a6 a7 a8 a9 a10 a11 a12
  omega

#print axioms test_nn1_ten
#print axioms test_pn3_ten
#print axioms test_pn3_eleven
#print axioms test_pn1
#print axioms test_pp1
#print axioms test_pp3
#print axioms test_nn3
#print axioms test_nn1
#print axioms test_np1
#print axioms test_np3
end CGGap


