import GapExact
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy JungPersistence
private theorem scaledLoose {x y : Int} (n : Nat) (le : x≤y) : (n:Int)*x ≤ (n:Int)*y :=
  Int.mul_le_mul_of_nonneg_left le (Int.ofNat_nonneg n)


theorem loosep24 {a b c d e f g h i j k l m : Int} (eq : a= 24) (bias : a-b-c= 0)
    (a1 : UnitStep (a-2*b+d+e)) (a2 : b-2*c+f=0)
    (a3 : UnitStep (c-2*d+g+h)) (a4 : UnitStep (d-2*e+i))
    (a5 : UnitStep (e-2*f+j)) (a6 : UnitStep (f-2*g+k+l)) (a7 : UnitStep (g-2*h+m))
    (a8 : h≤2*i) (a9 : i≤2*j) (a10 : j≤2*k)
    (a11 : k≤2*l) (a12 : l≤2*m) : False := by
  have lin0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaledLoose 312 a1.2) (scaledLoose 200 a3.2)) (scaledLoose 88 a4.2)) (scaledLoose 136 a5.1)) (scaledLoose 161 a6.2)) (scaledLoose 122 a7.2)) (scaledLoose 44 a8)) (scaledLoose 136 a10)) (scaledLoose 111 a11)) (scaledLoose 61 a12))
  have lin1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaledLoose 159 a1.1) (scaledLoose 40 a3.1)) (scaledLoose 79 a4.2)) (scaledLoose 317 a5.2)) (scaledLoose 40 a7.2)) (scaledLoose 120 a8)) (scaledLoose 161 a9)) (scaledLoose 5 a10)) (scaledLoose 10 a11)) (scaledLoose 20 a12))
  clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  omega

theorem loosep26 {a b c d e f g h i j k l m : Int} (eq : a= 26) (bias : a-b-c= 2)
    (a1 : UnitStep (a-2*b+d+e)) (a2 : b-2*c+f=0)
    (a3 : UnitStep (c-2*d+g+h)) (a4 : UnitStep (d-2*e+i))
    (a5 : UnitStep (e-2*f+j)) (a6 : UnitStep (f-2*g+k+l)) (a7 : UnitStep (g-2*h+m))
    (a8 : h≤2*i) (a9 : i≤2*j) (a10 : j≤2*k)
    (a11 : k≤2*l) (a12 : l≤2*m) : False := by
  have fixed : b=16 := by
    have lin0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaledLoose 312 a1.2) (scaledLoose 200 a3.2)) (scaledLoose 88 a4.2)) (scaledLoose 136 a5.1)) (scaledLoose 161 a6.2)) (scaledLoose 122 a7.2)) (scaledLoose 44 a8)) (scaledLoose 136 a10)) (scaledLoose 111 a11)) (scaledLoose 61 a12))
    have lin1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaledLoose 3 a1.1) (scaledLoose 3 a4.2)) (scaledLoose 9 a5.2)) (scaledLoose 1 a6.2)) (scaledLoose 2 a7.2)) (scaledLoose 4 a8)) (scaledLoose 5 a9)) (scaledLoose 1 a10)) (scaledLoose 1 a11)) (scaledLoose 1 a12))
    clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    omega
  have lin2 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaledLoose 15 a1.1) (scaledLoose 15 a5.2)) (scaledLoose 1 a6.2)) (scaledLoose 2 a7.2)) (scaledLoose 4 a8)) (scaledLoose 8 a9)) (scaledLoose 1 a10)) (scaledLoose 1 a11)) (scaledLoose 1 a12))
  have lin3 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scaledLoose 15 a4.2) (scaledLoose 30 a5.2)) (scaledLoose 4 a6.2)) (scaledLoose 8 a7.2)) (scaledLoose 16 a8)) (scaledLoose 17 a9)) (scaledLoose 4 a10)) (scaledLoose 4 a11)) (scaledLoose 4 a12))
  clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  omega

#print axioms loosep24
#print axioms loosep26
end CGGap
