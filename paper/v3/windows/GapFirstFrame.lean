import GapLoose
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

structure FirstFrame (p : Vec) : Prop where
  a1 : UnitStep (p 1-2*p 2+p 4+p 5)
  a2 : p 2-2*p 3+p 6=0
  a3 : UnitStep (p 3-2*p 4+p 7+p 8)
  a4 : UnitStep (p 4-2*p 5+p 9)
  a5 : UnitStep (p 5-2*p 6+p 10)
  a6 : UnitStep (p 6-2*p 7+p 11+p 12)
  a7 : UnitStep (p 7-2*p 8+p 13)
  a8 : p 8-2*p 9+p 14≤1
  a9 : p 9-2*p 10+p 15≤1
  a10 : p 10-2*p 11+p 16+p 17≤2
  a11 : p 11-2*p 12+p 18≤1
  a12 : p 12-2*p 13+p 19≤1

theorem firstFrame {v : Vec} {n : Nat} (hn : 19≤n) (hv : Free 10 v)
    (extra : v 10-v 11≤2) (s11 : v 11-v 12≤1) (s12 : v 12-v 13≤1) :
    FirstFrame (rho v n) ∧ v 1=rho v n 1-rho v n 2-rho v n 3 := by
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
  have a10 : p 10-2*p 11+p 16+p 17≤2 := by
    have e := inc2 v (by decide : 10≤15) (by omega : 15+2≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := extra
    rw [e] at s
    simp only [Nat.reduceAdd] at s
    unfold p; omega
  have a11 : p 11-2*p 12+p 18≤1 := by
    have e := inc1 v (by decide : 11≤17) (by omega : 17+1≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := s11
    rw [e] at s
    simp only [Nat.reduceAdd] at s
    unfold p; omega
  have a12 : p 12-2*p 13+p 19≤1 := by
    have e := inc1 v (by decide : 12≤18) (by omega : 18+1≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    have s := s12
    rw [e] at s
    simp only [Nat.reduceAdd] at s
    unfold p; omega
  exact ⟨⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12⟩,first⟩

/-- Positive weights of reflected paths at the smallest triangle k=10.
For a non-reflected path the original step bound suffices. -/
def Pair (w z : Int) := (w= -24 ∧ z=0) ∨ (w= -26 ∧ z= -2)

theorem Pair.root {w z : Int} (p : Pair w z) : Root w z := Or.inr p

theorem low_pair {n : Nat} {v : Vec} (hn : 19≤n) (hv : Free 10 v)
    (extra : v 10-v 11≤2) (s11 : v 11-v 12≤1) (s12 : v 12-v 13≤1)
    (goal : (Pair (dot n v) (v 1) ∧ v 10-v 11≤1) ∨ Pair (-(dot n v)) (-(v 1)))
    (pos : ∀ i, 14≤i → i≤n → 0<rho v n i) : False := by
  obtain ⟨fr,first⟩ := firstFrame hn hv extra s11 s12
  rw [first,←first_rho v (by omega : 1≤n)] at goal
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12⟩ := fr
  have p8 := pos 14 (by decide) (by omega)
  have p9 := pos 15 (by decide) (by omega)
  have p10 := pos 16 (by decide) (by omega)
  have p10' := pos 17 (by decide) (by omega)
  have p11 := pos 18 (by decide) (by omega)
  have p12 := pos 19 (by decide) (by omega)
  rcases goal with ⟨p,u⟩|p
  · have e := inc2 v (by decide : 10≤15) (by omega : 15+2≤n)
      (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
    rw [e] at u
    simp only [Nat.reduceAdd] at u
    apply frame_targets p.root.up a1 a2 a3 a4 a5 a6 a7 <;> omega
  rcases p with ⟨x,y⟩|⟨x,y⟩
  · apply loosep24 (by omega : rho v n 1=24) (by omega : rho v n 1-rho v n 2-rho v n 3=0)
      a1 a2 a3 a4 a5 a6 a7 <;> omega
  · apply loosep26 (by omega : rho v n 1=26) (by omega : rho v n 1-rho v n 2-rho v n 3=2)
      a1 a2 a3 a4 a5 a6 a7 <;> omega

#print axioms firstFrame
#print axioms low_pair
end CGGap
