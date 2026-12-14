import GapRamp
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy DigitTransfer

theorem tail_one {m i j : Nat} {v : Vec} (h : Ramp v m i)
    (gm : g m=i+1) (lo : i+2≤j) (hi : j≤m) : rho v m j=1 := by
  by_cases eq : j=m
  · subst j
    have := rho_tail_sum v (Nat.le_refl m) (by omega)
    have := h.1
    omega
  have step := rho_tail_step v (by omega : j<m) (by omega)
  have st := h.2.2 j (by omega) (by omega) (by omega)
  have ind := tail_one h gm (by omega : i+2≤j+1) (by omega)
  omega
termination_by m-j

theorem tail_two {m i : Nat} {v : Vec} (h : Ramp v m i)
    (gm : g m=i+1) (small : i+2≤m) : rho v m (i+1)=2 := by
  have step := rho_tail_step v (by omega : i+1<m) (by omega)
  rw [show i+1+1=i+2 by omega,tail_one h gm (by omega : i+2≤i+2) small,h.2.1] at step
  omega

/-- At all positions including the right endpoint the run contains at least
    min(l+1,k+1) twos. A boundary double jump is avoided by stopping at h=1. -/
theorem ramp_run {k l m : Nat} {v : Vec} (hk : 5≤k) (hl : l≤k+1)
    (hm : m=T (k+1)+2+l) (hv : Free m v) (h : Ramp v m (T k+l)) :
    TwoRun v m k (min (l+1) (k+1)) := by
  have a := tri_step k
  have gm : g m=T k+l+1 := by rw [hm,g_block k l hl]
  have low := tri_lower (by omega : 2≤k)
  have small : T k+l+2≤m := by omega
  have last := tail_two h gm small
  let rec upper (j : Nat) (lo : 1≤j) (hi : j≤l+1) :
      2≤rho v m (T k+j) := by
    by_cases e : j=l+1
    · rw [show T k+j=T k+l+1 by omega,last]; omega
    have child := tail_one h gm (by omega : T k+l+2≤T (k+1)+2+j) (by omega)
    by_cases ordinary : j≤k
    · have eq := inner_eq v (by omega : 2≤k) lo ordinary (by omega : T (k+1)+2+j≤m)
      have ind := upper (j+1) (by omega) (by omega)
      have st := h.2.2 (T k+l) (by omega) (by omega) (by omega)
      have step : -1≤v (T k+j)-v (T k+j+1) := by
        by_cases jl : j=l
        · subst j; omega
        · exact (hv.step (T k+j) (by omega) (by omega)).1
      rw [show T k+(j+1)=T k+j+1 by omega] at ind
      omega
    · have end_ : j=l ∧ l=k+1 := by omega
      have e1 : T k+j=T (k+1) := by omega
      have e2 : c (T k+j)=m-1 := by
        rw [e1,c_tri (by omega),tri_step (k+1)]
        omega
      have val := expand v (m:=m) (by omega : T k+j≤m-1) (by omega) e2
      have endv := rho_tail_sum v (by omega : T k+j+1≤m) (by omega)
      have endwt := tail_one h gm (by omega : T k+l+2≤m) (by omega)
      have s := h.2.2 (T k+j) (by omega) (by omega) (by omega)
      rw [total] at endv
      have step := total.eq_2 (rho v m) (m-1)
      rw [show (m-1).succ=m by omega,show m-1+1=m by omega] at step
      rw [show T k+l+1=T k+j+1 by omega] at last
      omega
  termination_by l+1-j
  intro j lo hi
  exact upper j lo (by omega)

#print axioms ramp_run
end CGGap
