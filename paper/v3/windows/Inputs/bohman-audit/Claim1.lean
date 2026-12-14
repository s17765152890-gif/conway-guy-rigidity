import Claim2

namespace BohmanElim
open BohmanWindow

/-- In the terminal window every later correction contributes at coordinate i. -/
theorem rho_tail_sum (v : Vec) {m i : Nat} (hi : i≤m) (hg : g m≤i) :
    rho v m i = v i + (total (rho v m) m - total (rho v m) i) := by
  have reach : m≤c i := max_iff.mpr hg
  have front := below_front v m (i+1) i (Nat.lt_succ_self i)
  simp only [Nat.min_eq_left reach,Nat.add_sub_cancel,Nat.min_eq_left hi] at front
  change v i - w v m (i+1) i = _
  omega

/-- Subtract consecutive tail sums. Only the correction at i+1 remains. -/
theorem rho_tail_step (v : Vec) {m i : Nat} (hi : i<m) (hg : g m≤i) :
    rho v m i = 2*rho v m (i+1) + v i - v (i+1) := by
  have here := rho_tail_sum v (Nat.le_of_lt hi) hg
  have next := rho_tail_sum v (by omega : i+1≤m) (by omega : g m≤i+1)
  rw [total] at next
  omega

/-- Bohman §2, Claim 1: positivity propagates from m down through g(m). -/
theorem claim1 (v : Vec) {m i : Nat} (hs : Smooth m v) (hm : 0<v m)
    (hi : i≤m) (hg : g m≤i) : 0<rho v m i := by
  by_cases e : i=m
  · subst i
    have eq := rho_tail_sum v (Nat.le_refl m) hg
    omega
  · have pos := claim1 v hs hm (by omega : i+1≤m) (by omega : g m≤i+1)
    have rise := (hs.2 i (by omega)).2
    rw [rho_tail_step v (by omega : i<m) hg]
    omega
termination_by m-i

theorem terminal_window_not_smooth (v : Vec) {m t : Nat} (hs : Smooth m v)
    (hm : 0<v m) (ht : 2≤t) (tm : t≤m) (hg : g m≤t) :
    ¬BohmanAudit.smooth 0 (coords (w v m t) 0 m) :=
  claim2_list v ht tm (fun _ lo hi => claim1 v hs hm hi (Nat.le_trans hg lo))

#print axioms rho_tail_step
#print axioms claim1
#print axioms terminal_window_not_smooth
end BohmanElim
