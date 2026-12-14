import GapCut
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

private theorem scale {x y : Int} (n : Nat) (le : x≤y) : (n:Int)*x ≤ (n:Int)*y :=
  Int.mul_le_mul_of_nonneg_left le (Int.ofNat_nonneg n)

theorem upper_test {a b c d e f g h i j k l m : Int}
    (goal : a=50 ∨ a= -50) (bias : 6≤a-b-c)
    (a1 : UnitStep (a-2*b+d+e)) (a2 : b-2*c+f=0)
    (a3 : UnitStep (c-2*d+g+h))
    (a4 : UnitStep (d-2*e+i)) (a5 : UnitStep (e-2*f+j))
    (a6 : UnitStep (f-2*g+k+l)) (a7 : UnitStep (g-2*h+m))
    (a8 : h≤2*i) (a9 : i≤2*j) (a10 : j+1≤2*k) (a11 : k≤2*l) (a12 : l≤2*m) :
    False := by
  have lin := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (scale 2283 a1.2) (scale 2280 a3.2)) (scale 2277 a4.2)) (scale 2271 a5.2)) (scale 2260 a6.2)) (scale 2240 a7.2)) (scale 2200 a8)) (scale 2123 a9)) (scale 1975 a10)) (scale 1690 a11)) (scale 1120 a12))
  clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  omega

theorem upper_pos_excluded {v : Vec} {n : Nat} (hn : 19≤n) (hv : Free n v) (high : 6≤v 1)
    (ht : dot n v=50 ∨ dot n v= -50)
    (pos : ∀ i, 14≤i → i≤n → 0<rho v n i) : False := by
  let p := rho v n
  have ha : p 1 = 50 ∨ p 1 = -50 := by
    change rho v n 1 = 50 ∨ rho v n 1 = -50
    rwa [first_rho v (by omega)]
  have hx := expand v (by decide : 1≤3) (by omega : 3≤n) (endpoint (by decide) (by decide))
  have first : v 1=p 1-p 2-p 3 := by
    change v 1=p 1+total p 1-total p 3 at hx
    change v 1=p 1+((0:Int)+p 1)-(((0:Int)+p 1+p 2)+p 3) at hx
    omega
  have hb := high
  rw [first] at hb
  refine upper_test (a:=p 1) (b:=p 2) (c:=p 3) (d:=p 4) (e:=p 5) (f:=p 6)
    (g:=p 7) (h:=p 8) (i:=p 9) (j:=p 10) (k:=p 11) (l:=p 12) (m:=p 13)
    ha hb ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have e := inc2 v (by decide : 1≤3) (by omega : 3+2≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := hv.step 1 (by decide) (by omega)
    rw [e] at s
    exact s
  · have e := inc1 v (by decide : 2≤5) (by omega : 5+1≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    rw [hv.fixed,Int.sub_self] at e
    exact e.symm
  · have e := inc2 v (by decide : 3≤6) (by omega : 6+2≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := hv.step 3 (by decide) (by omega)
    rw [e] at s
    exact s
  · have e := inc1 v (by decide : 4≤8) (by omega : 8+1≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := hv.step 4 (by decide) (by omega)
    rw [e] at s
    exact s
  · have e := inc1 v (by decide : 5≤9) (by omega : 9+1≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := hv.step 5 (by decide) (by omega)
    rw [e] at s
    exact s
  · have e := inc2 v (by decide : 6≤10) (by omega : 10+2≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := hv.step 6 (by decide) (by omega)
    rw [e] at s
    exact s
  · have e := inc1 v (by decide : 7≤12) (by omega : 12+1≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := hv.step 7 (by decide) (by omega)
    rw [e] at s
    exact s
  · have e := inc1 v (by decide : 8≤13) (by omega : 13+1≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := (hv.step 8 (by decide) (by omega)).2
    rw [e] at s
    have pos1 := pos 14 (by decide) (by omega)
    simp only [Nat.reduceAdd] at s
    unfold p; omega
  · have e := inc1 v (by decide : 9≤14) (by omega : 14+1≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := (hv.step 9 (by decide) (by omega)).2
    rw [e] at s
    have pos1 := pos 15 (by decide) (by omega)
    simp only [Nat.reduceAdd] at s
    unfold p; omega
  · have e := inc2 v (by decide : 10≤15) (by omega : 15+2≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := (hv.step 10 (by decide) (by omega)).2
    rw [e] at s
    have pos1 := pos 16 (by decide) (by omega)
    have pos2 := pos 17 (by decide) (by omega)
    simp only [Nat.reduceAdd] at s
    unfold p; omega
  · have e := inc1 v (by decide : 11≤17) (by omega : 17+1≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := (hv.step 11 (by decide) (by omega)).2
    rw [e] at s
    have pos1 := pos 18 (by decide) (by omega)
    simp only [Nat.reduceAdd] at s
    unfold p; omega
  · have e := inc1 v (by decide : 12≤18) (by omega : 18+1≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := (hv.step 12 (by decide) (by omega)).2
    rw [e] at s
    have pos1 := pos 19 (by decide) (by omega)
    simp only [Nat.reduceAdd] at s
    unfold p; omega
#print axioms upper_pos_excluded
end CGGap
