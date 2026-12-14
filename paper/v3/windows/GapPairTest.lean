import GapOriginal
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy
private theorem mult {x y : Int} (n : Nat) (le : x≤y) : (n:Int)*x ≤ (n:Int)*y :=
  Int.mul_le_mul_of_nonneg_left le (Int.ofNat_nonneg n)

theorem testn24 {a b c d e f g h i j k l m : Int} (eq : a= -24) (bias : a-b-c= 0)
    (a1 : UnitStep (a-2*b+d+e)) (a2 : b-2*c+f=0)
    (a3 : UnitStep (c-2*d+g+h)) (a4 : UnitStep (d-2*e+i))
    (a5 : UnitStep (e-2*f+j)) (a6 : UnitStep (f-2*g+k+l)) (a7 : UnitStep (g-2*h+m))
    (a8 : h≤2*i) (a9 : i≤2*j) (a10 : j+1≤2*k)
    (a11 : k≤2*l) (a12 : l≤2*m) : False := by
  have lin0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (mult 312 a1.2) (mult 200 a3.2)) (mult 88 a4.2)) (mult 136 a5.1)) (mult 161 a6.2)) (mult 122 a7.2)) (mult 44 a8)) (mult 136 a10)) (mult 111 a11)) (mult 61 a12))
  have lin1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (mult 159 a1.1) (mult 40 a3.1)) (mult 79 a4.2)) (mult 317 a5.2)) (mult 40 a7.2)) (mult 120 a8)) (mult 161 a9)) (mult 5 a10)) (mult 10 a11)) (mult 20 a12))
  clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  omega

theorem testp24 {a b c d e f g h i j k l m : Int} (eq : a= 24) (bias : a-b-c= 0)
    (a1 : UnitStep (a-2*b+d+e)) (a2 : b-2*c+f=0)
    (a3 : UnitStep (c-2*d+g+h)) (a4 : UnitStep (d-2*e+i))
    (a5 : UnitStep (e-2*f+j)) (a6 : UnitStep (f-2*g+k+l)) (a7 : UnitStep (g-2*h+m))
    (a8 : h≤2*i) (a9 : i≤2*j) (a10 : j+1≤2*k)
    (a11 : k≤2*l) (a12 : l≤2*m) : False := by
  have lin0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (mult 312 a1.2) (mult 200 a3.2)) (mult 88 a4.2)) (mult 136 a5.1)) (mult 161 a6.2)) (mult 122 a7.2)) (mult 44 a8)) (mult 136 a10)) (mult 111 a11)) (mult 61 a12))
  have lin1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (mult 159 a1.1) (mult 40 a3.1)) (mult 79 a4.2)) (mult 317 a5.2)) (mult 40 a7.2)) (mult 120 a8)) (mult 161 a9)) (mult 5 a10)) (mult 10 a11)) (mult 20 a12))
  clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  omega

theorem testn26 {a b c d e f g h i j k l m : Int} (eq : a= -26) (bias : a-b-c= -2)
    (a1 : UnitStep (a-2*b+d+e)) (a2 : b-2*c+f=0)
    (a3 : UnitStep (c-2*d+g+h)) (a4 : UnitStep (d-2*e+i))
    (a5 : UnitStep (e-2*f+j)) (a6 : UnitStep (f-2*g+k+l)) (a7 : UnitStep (g-2*h+m))
    (a8 : h≤2*i) (a9 : i≤2*j) (a10 : j+1≤2*k)
    (a11 : k≤2*l) (a12 : l≤2*m) : False := by
  have fixed1 : b= -16 := by
    have lin0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (mult 312 a1.2) (mult 200 a3.2)) (mult 88 a4.2)) (mult 136 a5.1)) (mult 161 a6.2)) (mult 122 a7.2)) (mult 44 a8)) (mult 136 a10)) (mult 111 a11)) (mult 61 a12))
    have lin1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (mult 144 a1.1) (mult 40 a3.1)) (mult 64 a4.2)) (mult 272 a5.2)) (mult 5 a6.1)) (mult 30 a7.2)) (mult 100 a8)) (mult 136 a9)) (mult 5 a11)) (mult 15 a12))
    clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    omega
  have fixed2 : c= -8 := by
    clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    omega
  have fixed3 : d= -4 := by
    have lin0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (mult 32 a3.2) (mult 5 a4.1)) (mult 10 a5.1)) (mult 24 a6.2)) (mult 16 a7.2)) (mult 5 a9)) (mult 20 a10)) (mult 16 a11)) (mult 8 a12))
    have lin1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (mult 97 a1.2) (mult 8 a3.1)) (mult 48 a4.2)) (mult 1 a5.1)) (mult 8 a7.2)) (mult 24 a8)) (mult 1 a10)) (mult 2 a11)) (mult 4 a12))
    clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    omega
  have fixed5 : f= 0 := by
    clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    omega
  have fixed6 : g= 0 := by
    have lin0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (mult 3 a4.1) (mult 6 a5.1)) (mult 16 a6.2)) (mult 3 a9)) (mult 12 a10)) (mult 8 a11))
    have lin1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (mult 64 a3.2) (mult 1 a4.1)) (mult 2 a5.1)) (mult 32 a7.2)) (mult 1 a9)) (mult 4 a10)) (mult 8 a11)) (mult 16 a12))
    clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    omega
  have lin0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (mult 3 a5.1) (mult 4 a6.2)) (mult 3 a10)) (mult 2 a11))
  have lin1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (mult 3 a4.1) (mult 8 a6.2)) (mult 3 a9)) (mult 6 a10)) (mult 4 a11))
  clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  omega

theorem testp26 {a b c d e f g h i j k l m : Int} (eq : a= 26) (bias : a-b-c= 2)
    (a1 : UnitStep (a-2*b+d+e)) (a2 : b-2*c+f=0)
    (a3 : UnitStep (c-2*d+g+h)) (a4 : UnitStep (d-2*e+i))
    (a5 : UnitStep (e-2*f+j)) (a6 : UnitStep (f-2*g+k+l)) (a7 : UnitStep (g-2*h+m))
    (a8 : h≤2*i) (a9 : i≤2*j) (a10 : j+1≤2*k)
    (a11 : k≤2*l) (a12 : l≤2*m) : False := by
  have lin0 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (mult 312 a1.2) (mult 200 a3.2)) (mult 88 a4.2)) (mult 136 a5.1)) (mult 161 a6.2)) (mult 122 a7.2)) (mult 44 a8)) (mult 136 a10)) (mult 111 a11)) (mult 61 a12))
  have lin1 := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (mult 3 a1.1) (mult 3 a4.2)) (mult 9 a5.2)) (mult 1 a6.2)) (mult 2 a7.2)) (mult 4 a8)) (mult 5 a9)) (mult 1 a10)) (mult 1 a11)) (mult 1 a12))
  clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  omega

#print axioms testn24
#print axioms testp24
#print axioms testn26
#print axioms testp26
end CGGap

