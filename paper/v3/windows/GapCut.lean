import GapSeed
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

structure Free (n : Nat) (v : Vec) : Prop where
  fixed : v 2 = v 3
  step : ∀ i, 1≤i → i<n → UnitStep (v i-v (i+1))

theorem Free.restrict {n k : Nat} {v : Vec} (hv : Free n v) (h : k≤n) : Free k v :=
  ⟨hv.fixed,fun i hi hk => hv.step i hi (by omega)⟩

theorem Free.neg {n : Nat} {v : Vec} (hv : Free n v) : Free n (fun i => -v i) := by
  refine ⟨by simp [hv.fixed],?_⟩
  intro i hi hn
  have ⟨l,h⟩ := hv.step i hi hn
  unfold UnitStep; omega

theorem Free.defect {n : Nat} {v : Vec} (hv : Free n v) :
    dot n v - v n * (cgU n:Int) ≤ P n := by
  induction n with
  | zero => simp [dot,total,cgU_zero,P]
  | succ n ih =>
    have hi := ih (hv.restrict (by omega))
    have le : (v n-v (n+1))*(cgU n:Int) ≤ cgU n := by
      by_cases z : n=0
      · simp [z,cgU_zero]
      have a := Int.mul_le_mul_of_nonneg_right (hv.step n (by omega) (by omega)).2
        (Int.ofNat_nonneg (cgU n))
      rwa [Int.one_mul] at a
    rw [dot_step,P,d,Nat.add_sub_cancel,Int.mul_sub]
    rw [Int.sub_mul] at le
    omega

theorem Free.bounded_end {n : Nat} {v : Vec} (hv : Free n v) (hn : 8≤n)
    (ht : dot n v=50 ∨ dot n v= -50) : UnitStep (v n) := by
  have a := Free.defect hv
  have b := Free.defect hv.neg
  rw [negdot,Int.neg_mul] at b
  have recu := cgU_rec_add (by omega : 2≤n+1)
  rw [Nat.add_sub_cancel] at recu
  have m := margin hn
  constructor
  · apply Classical.byContradiction; intro h
    have := Int.mul_le_mul_of_nonneg_right (show v n≤ -2 by omega) (Int.ofNat_nonneg (cgU n))
    omega
  · apply Classical.byContradiction; intro h
    have := Int.mul_le_mul_of_nonneg_right (show 2≤v n by omega) (Int.ofNat_nonneg (cgU n))
    omega

theorem Free.big_cost {n : Nat} {v : Vec} (hv : Free n v) (hn : 8≤n) (h : v n<0) :
    dot n v - d (n+1) < -50 := by
  have a := Free.defect hv
  have m := margin hn
  have p := Int.mul_le_mul_of_nonneg_right (show v n ≤ -1 by omega) (Int.ofNat_nonneg (cgU n))
  rw [Int.neg_one_mul] at p
  rw [d,Nat.add_sub_cancel]; omega


/-- Below the triangular stopping point the path is exactly unchanged.
    Above it all uneliminated entries vanish. -/
theorem last_cut (v : Vec) {m t : Nat} (hv : Free m v)
    (ht : 15≤t) (tm : t≤g m) (bad : rho v m (t-1)≤0)
    (pos : ∀ j, t≤j → j≤m → 0<rho v m j)
    (target : dot m v=50 ∨ dot m v= -50) :
    let a := g t-1
    8≤a ∧ a<m ∧ v a= -1 ∧ dot a v=dot m v ∧
      ∀ j, a<j → j≤m → v j=w v m t j := by
  let a := g t-1
  let z : Vec := fun j => v j-w v m t j
  have bt := bounds (by omega : 2≤t)
  have ha : a<g t ∧ a<t := by unfold a g; omega
  have floor : 8≤a := by
    have h := mono ht
    have base : g 15=10 := by decide
    unfold a; omega
  have mt : t≤m := by unfold g at tm; omega
  have same (i : Nat) (h : i≤a) : z i=v i := by
    dsimp [z]; rw [front_zero v (by omega : i<g t)]; omega
  have edge : z (t-1)≤0 := by
    unfold rho at bad
    rw [show t-1+1=t by omega] at bad
    exact bad
  have inc (i : Nat) (lo : a≤i) (hi : i<t-1) : z i≤z (i+1) := by
    have := front_fall v tm (by unfold a at lo; omega : g t≤i+1) (by omega) pos
    have := (hv.step i (by omega) (by omega)).2
    dsimp [z]; omega
  have nonpos (i : Nat) (lo : a≤i) (hi : i≤m) : z i≤0 := by
    by_cases e : t≤i
    · dsimp [z]; rw [right_agreement v e hi]; omega
    · exact Int.le_trans (chain (by omega : i≤t-1) (fun j l r => inc j (by omega) r)) edge
  obtain ⟨s,p,left,r,lo,hi,old,newEnd⟩ := jump_in_range (by omega : 3≤t) tm
  change a≤s at left
  have strict : z s<z (s+1) := by
    have := drop_pair v r lo hi old newEnd (by omega) pos
    have := (hv.step s (by omega) (by omega)).2
    dsimp [z]; omega
  have neg : v a<0 := by
    have := chain (z:=z) left (fun j l u => inc j l (by omega))
    have := nonpos (s+1) (by omega) (by omega)
    rw [←same a (by omega)]; omega
  have eq : dot m z=dot m v := by
    have lin : dot m z=dot m v+(-1)*dot m (w v m t) := by
      unfold dot
      rw [← total_lin]
      apply total_congr
      intro j _ _
      simp [z,Int.add_mul,Int.sub_eq_add_neg,Int.neg_mul]
    rw [lin,w_dot v m t (by omega)]; simp
  have ea : dot a z=dot a v := by
    apply total_congr; intro j _ h; rw [same j h]
  have equal : dot m z=dot a z := by
    rcases tail_cost z (by omega : a≤m) (fun i l u => nonpos i (by omega) u) with e|cost
    · exact e
    · have := Free.big_cost (hv.restrict (by omega : a≤m)) floor neg
      omega
  have near := Free.bounded_end (hv.restrict (by omega : a≤m)) floor
    (by rwa [← ea,←equal,eq])
  have noninc (i : Nat) (lo : a≤i) (hi : i≤m) : dot i z≤dot a z := by
    rcases tail_cost z lo (fun j l u => nonpos j (by omega) (by omega)) with e|cost
    · omega
    · have := dpos (by omega : 1≤a+1); omega
  change 8≤a ∧ a<m ∧ v a= -1 ∧ dot a v=dot m v ∧ _
  refine ⟨floor,by omega,by have := near.1; omega,by omega,?_⟩
  intro j lo hi
  change a<j at lo
  have h := nonpos j (by omega) hi
  have e : z j=0 := by
    have lower : dot a z≤dot j z := by
      rcases tail_cost z hi (fun i l u => nonpos i (by omega) u) with e|cost
      · omega
      · have := dpos (by omega : 1≤j+1); omega
    have u := noninc (j-1) (by omega) (by omega)
    by_cases ne : z j<0
    · have prod := prod_le (by omega : 1≤j) (show z j≤ -1 by omega)
      rw [Int.neg_one_mul] at prod
      have := dpos (by omega : 1≤j)
      have plus := dot_step z (j-1)
      rw [show j-1+1=j by omega] at plus
      omega
    · omega
  dsimp [z] at e; omega

theorem free_pos (v : Vec) {m i : Nat} (hv : Free m v) (hm : 0<v m)
    (hl : 1≤i) (hi : i≤m) (hg : g m≤i) : 0<rho v m i := by
  by_cases e : i=m
  · subst i
    have eq := rho_tail_sum v (Nat.le_refl m) hg
    omega
  · have pos := free_pos v hv hm (by omega) (by omega : i+1≤m) (by omega : g m≤i+1)
    have rise := (hv.step i hl (by omega)).1
    rw [rho_tail_step v (by omega : i<m) hg]
    omega
termination_by m-i


#print axioms last_cut
end CGGap
