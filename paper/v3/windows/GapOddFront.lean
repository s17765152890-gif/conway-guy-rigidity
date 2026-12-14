import GapOddTest
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

structure Frame (p : Vec) : Prop where
  a1 : UnitStep (p 1-2*p 2+p 4+p 5)
  a2 : p 2-2*p 3+p 6=0
  a3 : UnitStep (p 3-2*p 4+p 7+p 8)
  a4 : UnitStep (p 4-2*p 5+p 9)
  a5 : UnitStep (p 5-2*p 6+p 10)
  a6 : UnitStep (p 6-2*p 7+p 11+p 12)
  a7 : UnitStep (p 7-2*p 8+p 13)
  a8 : p 8-2*p 9+p 14≤1
  a9 : p 9-2*p 10+p 15≤1
  a10 : p 10-2*p 11+p 16+p 17≤1
  a11 : p 11-2*p 12+p 18≤1
  a12 : p 12-2*p 13+p 19≤1

theorem frame {v : Vec} {n : Nat} (hn : 19≤n) (hv : Free 13 v) :
    Frame (rho v n) ∧ v 1=rho v n 1-rho v n 2-rho v n 3 := by
  let p := rho v n
  have hx := expand v (by decide : 1≤3) (by omega : 3≤n) (endpoint (by decide) (by decide))
  have first : v 1=p 1-p 2-p 3 := by
    change v 1=p 1+total p 1-total p 3 at hx
    change v 1=p 1+((0:Int)+p 1)-(((0:Int)+p 1+p 2)+p 3) at hx
    omega
  have a1 : UnitStep (p 1-2*p 2+p 4+p 5) := by
    have e := inc2 v (by decide : 1≤3) (by omega : 3+2≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := hv.step 1 (by decide) (by omega)
    rw [e] at s
    exact s
  have a2 : p 2-2*p 3+p 6=0 := by
    have e := inc1 v (by decide : 2≤5) (by omega : 5+1≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    rw [hv.fixed,Int.sub_self] at e
    exact e.symm
  have a3 : UnitStep (p 3-2*p 4+p 7+p 8) := by
    have e := inc2 v (by decide : 3≤6) (by omega : 6+2≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := hv.step 3 (by decide) (by omega)
    rw [e] at s
    exact s
  have a4 : UnitStep (p 4-2*p 5+p 9) := by
    have e := inc1 v (by decide : 4≤8) (by omega : 8+1≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := hv.step 4 (by decide) (by omega)
    rw [e] at s
    exact s
  have a5 : UnitStep (p 5-2*p 6+p 10) := by
    have e := inc1 v (by decide : 5≤9) (by omega : 9+1≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := hv.step 5 (by decide) (by omega)
    rw [e] at s
    exact s
  have a6 : UnitStep (p 6-2*p 7+p 11+p 12) := by
    have e := inc2 v (by decide : 6≤10) (by omega : 10+2≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := hv.step 6 (by decide) (by omega)
    rw [e] at s
    exact s
  have a7 : UnitStep (p 7-2*p 8+p 13) := by
    have e := inc1 v (by decide : 7≤12) (by omega : 12+1≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := hv.step 7 (by decide) (by omega)
    rw [e] at s
    exact s
  have a8 : p 8-2*p 9+p 14≤1 := by
    have e := inc1 v (by decide : 8≤13) (by omega : 13+1≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := (hv.step 8 (by decide) (by omega)).2
    rw [e] at s
    simp only [Nat.reduceAdd] at s
    unfold p; omega
  have a9 : p 9-2*p 10+p 15≤1 := by
    have e := inc1 v (by decide : 9≤14) (by omega : 14+1≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := (hv.step 9 (by decide) (by omega)).2
    rw [e] at s
    simp only [Nat.reduceAdd] at s
    unfold p; omega
  have a10 : p 10-2*p 11+p 16+p 17≤1 := by
    have e := inc2 v (by decide : 10≤15) (by omega : 15+2≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := (hv.step 10 (by decide) (by omega)).2
    rw [e] at s
    simp only [Nat.reduceAdd] at s
    unfold p; omega
  have a11 : p 11-2*p 12+p 18≤1 := by
    have e := inc1 v (by decide : 11≤17) (by omega : 17+1≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := (hv.step 11 (by decide) (by omega)).2
    rw [e] at s
    simp only [Nat.reduceAdd] at s
    unfold p; omega
  have a12 : p 12-2*p 13+p 19≤1 := by
    have e := inc1 v (by decide : 12≤18) (by omega : 18+1≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := (hv.step 12 (by decide) (by omega)).2
    rw [e] at s
    simp only [Nat.reduceAdd] at s
    unfold p; omega
  exact ⟨⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12⟩,first⟩

/-- The smallest block distance k−ℓ at each of the four inner odd offsets. -/
def distance (s δ : Int) : Nat :=
  if s=1 then
    if δ= -3 then 10 else if δ= -1 then 4 else if δ=1 then 5 else 6
  else
    if δ= -3 then 3 else if δ= -1 then 1 else 7

def Inside (δ : Int) : Prop := δ= -3 ∨ δ= -1 ∨ δ=1 ∨ δ=3

theorem odd_front {v : Vec} {n k l : Nat} {s δ : Int}
    (hv : Free n v) (hn : n=T (k+1)+2+l) (hk : 5≤k) (hl : l≤k+1)
    (hs : s=1 ∨ s= -1) (hd : Inside δ)
    (bias : v 1=δ) (wt : dot n v= -50*s)
    (pos : ∀ i, 14≤i → i≤n → 0<rho v n i)
    (run : TwoRun v n k (min (l+1) (k+1))) :
    l+distance s δ≤k := by
  let p := rho v n
  have a := tri_step k
  have low := tri_mono hk
  change 15≤T k at low
  have nn : 19≤n := by omega
  obtain ⟨fr,first⟩ := frame nn (hv.restrict (by omega))
  change Frame p at fr
  change v 1=p 1-p 2-p 3 at first
  have goal : p 1= -50*s := by unfold p; rw [first_rho v (by omega),wt]
  have start : p 1-p 2-p 3=δ := by omega
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,h8,h9,h10,h11,h12⟩ := fr
  have bound (j : Nat) (lo : 14≤j) (hi : j≤19) : 1≤p j := pos j lo (by omega)
  have a8 : p 8≤2*p 9 := by have := bound 14 (by decide) (by decide); omega
  have a9 : p 9≤2*p 10 := by have := bound 15 (by decide) (by decide); omega
  have a10 : p 10+1≤2*p 11 := by
    have := bound 16 (by decide) (by decide)
    have := bound 17 (by decide) (by decide)
    omega
  have a11 : p 11≤2*p 12 := by have := bound 18 (by decide) (by decide); omega
  have a12 : p 12≤2*p 13 := by have := bound 19 (by decide) (by decide); omega
  have down := back_to_five hv pos hk (by omega : min (l+1) (k+1)≤k+1)
    (by omega) run
  have u10 (h : k<l+5) : p 10+3≤2*p 11 := by
    have z16 : 2≤p 16 := down 1 (by decide) (by omega)
    have z17 : 2≤p 17 := down 2 (by decide) (by omega)
    omega
  have u11 (h : k<l+4) : p 11+1≤2*p 12 := by
    have z18 : 2≤p 18 := down 3 (by decide) (by omega)
    omega
  have u12 (h : k<l+3) : p 12+1≤2*p 13 := by
    have z19 : 2≤p 19 := down 4 (by decide) (by omega)
    omega
  apply Classical.byContradiction; intro no
  rcases hs with rfl|rfl <;> rcases hd with rfl|rfl|rfl|rfl <;>
    simp +decide [distance] at no goal
  · have ten : 1≤p 10 := by
      apply Classical.byContradiction; intro cap
      exact test_pn3_ten goal start a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 (by omega)
    have eleven : p 11≤1 := by
      apply Classical.byContradiction; intro large
      exact test_pn3_eleven goal start a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 (by omega)
    have := first_bound hv pos ten eleven (by omega : 4≤k) (by omega)
    have := run 1 (by decide) (by omega)
    omega
  · exact test_pn1 goal start a1 a2 a3 a4 a5 a6 a7 a8 a9 (u10 (by omega)) (u11 (by omega)) a12
  · exact test_pp1 goal start a1 a2 a3 a4 a5 a6 a7 a8 a9 (u10 (by omega)) a11 a12
  · exact test_pp3 goal start a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  · exact test_nn3 goal start a1 a2 a3 a4 a5 a6 a7 a8 a9 (u10 (by omega)) (u11 (by omega)) (u12 (by omega))
  · have ten := test_nn1_ten goal start a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    have prev : 0≤rho v n (T 4) := Int.le_trans (by decide) ten
    have back := run_back hv (by decide : 2≤4) (by decide : 5≤4+1)
      (by change 15+6≤n; omega) prev
      (show TwoRun v n (4+1) (5+1) from fun j lo hi => down j lo (by omega))
    have z14 : 2≤p 14 := back 4 (by decide) (by decide)
    have z15 : 2≤p 15 := back 5 (by decide) (by decide)
    exact test_nn1 goal start a1 a2 a3 a4 a5 a6 a7 (by omega) (by omega)
      (u10 (by omega)) (u11 (by omega)) (u12 (by omega))
  · exact test_np1 goal start a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  · exact test_np3 goal start a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12

#print axioms frame
#print axioms odd_front
end CGGap
