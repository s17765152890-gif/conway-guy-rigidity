import GapLow
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

/-- Start at the prescribed bias, and pin the coefficient of u[2] to zero. -/
structure Path (n : Nat) (v : Vec) : Prop where
  bias : Band (v 1)
  fixed : v 2 = v 3
  step : ∀ i, 1 ≤ i → i < n → UnitStep (v i - v (i+1))

theorem Path.restrict {n k : Nat} {v : Vec} (hv : Path n v) (h : k≤n) : Path k v :=
  ⟨hv.bias,hv.fixed,fun i hi hk => hv.step i hi (by omega)⟩

theorem Path.neg {n : Nat} {v : Vec} (hv : Path n v) : Path n (fun i => -v i) := by
  obtain ⟨l,h,z,e⟩ := hv.bias
  refine ⟨⟨by omega,by omega,-z,by omega⟩,by simp [hv.fixed],?_⟩
  intro i hi hn
  have ⟨l',h'⟩ := hv.step i hi hn
  unfold UnitStep; omega

theorem negdot (n : Nat) (v : Vec) : dot n (fun i => -v i) = - dot n v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dot_step,dot_step,ih,Int.neg_mul]; omega

def P : Nat → Int
  | 0 => 0
  | n+1 => P n + cgU n

theorem margin {n : Nat} (h : 8≤n) : P n + 50 < (cgU (n+1):Int) := by
  induction h with
  | refl => decide
  | @step n h ih =>
    have a := BohmanElim.mass n
    rw [d_prefix] at a
    simp only [d,show n+2-1=n+1 by omega] at a
    change P (n+1)+50 < (cgU (n+2):Int)
    rw [P]; omega

theorem defect {n : Nat} {v : Vec} (hv : Path n v) :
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

theorem bounded_end {n : Nat} {v : Vec} (hv : Path n v) (hn : 8≤n)
    (ht : dot n v=50 ∨ dot n v= -50) : UnitStep (v n) := by
  have a := defect hv
  have b := defect hv.neg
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

theorem big_cost {n : Nat} {v : Vec} (hv : Path n v) (hn : 8≤n) (h : v n<0) :
    dot n v - d (n+1) < -50 := by
  have a := defect hv
  have m := margin hn
  have p := Int.mul_le_mul_of_nonneg_right (show v n ≤ -1 by omega) (Int.ofNat_nonneg (cgU n))
  rw [Int.neg_one_mul] at p
  rw [d,Nat.add_sub_cancel]; omega

theorem first_rho (v : Vec) {m : Nat} (hm : 1≤m) : rho v m 1=dot m v := by
  have eq (n : Nat) (lo : 1≤n) (u : n≤m) :
      dot n v-dot n (w v m 2)=v 1-w v m 2 1 := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases en : n=0
      · subst n
        change (0:Int)+v 1*1-(0+w v m 2 1*1)=_
        omega
      · rw [dot_step,dot_step,right_agreement v (by omega : 2≤n+1) u]
        have := ih (by omega) (by omega)
        omega
  have u := eq m hm (Nat.le_refl _)
  rw [w_dot v m 2 (by decide),Int.sub_zero] at u
  exact u.symm

theorem expand (v : Vec) {m i k : Nat} (hi : i≤k) (hm : k≤m) (hc : c i=k) :
    v i = rho v m i + total (rho v m) i - total (rho v m) k := by
  have h := below_front v m (i+1) i (by omega)
  simp only [hc,Nat.min_eq_right hm,Nat.add_sub_cancel,Nat.min_eq_left hi] at h
  conv => rhs; lhs; lhs; unfold rho
  omega

theorem inc1 (v : Vec) {m i k : Nat} (hi : i≤k) (hm : k+1≤m)
    (hc : c i=k) (hc' : c (i+1)=k+1) :
    v i-v (i+1) = rho v m i-2*rho v m (i+1)+rho v m (k+1) := by
  have p := expand v hi (by omega : k≤m) hc
  have q := expand v (by omega : i+1≤k+1) hm hc'
  rw [total,total] at q
  omega

theorem inc2 (v : Vec) {m i k : Nat} (hi : i≤k) (hm : k+2≤m)
    (hc : c i=k) (hc' : c (i+1)=k+2) :
    v i-v (i+1) = rho v m i-2*rho v m (i+1)+rho v m (k+1)+rho v m (k+2) := by
  have p := expand v hi (by omega : k≤m) hc
  have q := expand v (by omega : i+1≤k+2) hm hc'
  rw [total,total,total,show k+1+1=k+2 by omega] at q
  omega

#print axioms big_cost
#print axioms inc2
end CGGap
