import GapEdgeTest
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

theorem edge_front {v : Vec} {n : Nat} (hn : 19≤n) (hv : Free n v) (bias : v 1= -6)
    (ht : dot n v=50 ∨ dot n v= -50)
    (pos : ∀ i, 14≤i → i≤n → 0<rho v n i) :
    1≤rho v n 10 ∧
    ((∀ i, 11≤i → i≤18 → 2≤rho v n i) → (dot n v=50 ∨ 3≤rho v n 11) → False) := by
  let p := rho v n
  have ha : p 1 = 50 ∨ p 1 = -50 := by
    change rho v n 1 = 50 ∨ rho v n 1 = -50
    rwa [first_rho v (by omega)]
  have hx := expand v (by decide : 1≤3) (by omega : 3≤n) (endpoint (by decide) (by decide))
  have first : v 1=p 1-p 2-p 3 := by
    change v 1=p 1+total p 1-total p 3 at hx
    change v 1=p 1+((0:Int)+p 1)-(((0:Int)+p 1+p 2)+p 3) at hx
    omega
  have hb := bias
  rw [first] at hb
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
  have a8 : p 8≤2*p 9 := by
    have e := inc1 v (by decide : 8≤13) (by omega : 13+1≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := (hv.step 8 (by decide) (by omega)).2
    rw [e] at s
    have pos1 := pos 14 (by decide) (by omega)
    simp only [Nat.reduceAdd] at s
    unfold p; omega
  have a9 : p 9≤2*p 10 := by
    have e := inc1 v (by decide : 9≤14) (by omega : 14+1≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := (hv.step 9 (by decide) (by omega)).2
    rw [e] at s
    have pos1 := pos 15 (by decide) (by omega)
    simp only [Nat.reduceAdd] at s
    unfold p; omega
  have a10 : p 10+1≤2*p 11 := by
    have e := inc2 v (by decide : 10≤15) (by omega : 15+2≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := (hv.step 10 (by decide) (by omega)).2
    rw [e] at s
    have pos1 := pos 16 (by decide) (by omega)
    have pos2 := pos 17 (by decide) (by omega)
    simp only [Nat.reduceAdd] at s
    unfold p; omega
  have a11 : p 11≤2*p 12 := by
    have e := inc1 v (by decide : 11≤17) (by omega : 17+1≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := (hv.step 11 (by decide) (by omega)).2
    rw [e] at s
    have pos1 := pos 18 (by decide) (by omega)
    simp only [Nat.reduceAdd] at s
    unfold p; omega
  have a12 : p 12≤2*p 13 := by
    have e := inc1 v (by decide : 12≤18) (by omega : 18+1≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := (hv.step 12 (by decide) (by omega)).2
    rw [e] at s
    have pos1 := pos 19 (by decide) (by omega)
    simp only [Nat.reduceAdd] at s
    unfold p; omega
  refine ⟨ten_test ha hb a1 a2 a3 a4 a5 a6 a7 a8 a9 a11 a12,?_⟩
  intro row edge
  refine edge_test ha hb a1 a2 a3 a4 a5 a6 a7 ?_ ?_ ?_ ?_
    (row 11 (by decide) (by decide)) (row 12 (by decide) (by decide))
    (row 13 (by decide) (by decide)) ?_
  · have e := inc1 v (by decide : 8≤13) (by omega : 13+1≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := (hv.step 8 (by decide) (by omega)).2
    rw [e] at s
    have pos1 := row 14 (by decide) (by omega)
    simp only [Nat.reduceAdd] at s
    unfold p; omega
  · have e := inc1 v (by decide : 9≤14) (by omega : 14+1≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := (hv.step 9 (by decide) (by omega)).2
    rw [e] at s
    have pos1 := row 15 (by decide) (by omega)
    simp only [Nat.reduceAdd] at s
    unfold p; omega
  · have e := inc2 v (by decide : 10≤15) (by omega : 15+2≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := (hv.step 10 (by decide) (by omega)).2
    rw [e] at s
    have pos1 := row 16 (by decide) (by omega)
    have pos2 := row 17 (by decide) (by omega)
    simp only [Nat.reduceAdd] at s
    unfold p; omega
  · have e := inc1 v (by decide : 11≤17) (by omega : 17+1≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := (hv.step 11 (by decide) (by omega)).2
    rw [e] at s
    have pos1 := row 18 (by decide) (by omega)
    simp only [Nat.reduceAdd] at s
    unfold p; omega
  · unfold p; rw [first_rho v (by omega : 1≤n)]; exact edge

#print axioms edge_front
end CGGap
