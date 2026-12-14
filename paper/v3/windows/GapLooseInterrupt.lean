import GapStartRow
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy JungPersistence

/-- The last nonzero value at or after k must be negative. Its front
ends before the first disturbed step. -/
theorem right_anchor {k m h : Nat} {v : Vec} (hk : 19≤k) (km : k≤m)
    (hh : 13≤h) (low : Path h v) (gd : g m≤h+1)
    (up : ∀ i, 1≤i → i<m → v i-v (i+1)≤1)
    (head : v k<0) (tail : ∀ i, k≤i → i≤m → v i≤0) (goal : Anchor (dot m v) (v 1)) : False := by
  induction km with
  | refl =>
    have b : Anchor (dot k (fun i => -v i)) (-v 1) := by rw [negdot]; exact goal.flip
    apply anchor_break low.neg hk hh b (by omega)
    · intro i lo hi
      have := (low.step i lo (by omega)).1
      omega
    · intro i gl hi
      have gn : 1≤g k := by have := bounds (by omega : 2≤k); unfold g; omega
      apply tail_above (h:=0) (by omega) _ gl (by omega) hi
      intro j jl ju
      have := up j jl ju
      omega
  | @step m km ih =>
    change k≤m at km
    change g (m+1)≤h+1 at gd
    by_cases e : v (m+1)=0
    · have mg := mono (show m≤m+1 by omega)
      have p : Anchor (dot m v) (v 1) := by
        change Anchor (dot (m+1) v) (v 1) at goal
        rwa [dot_step,e,Int.zero_mul,Int.add_zero] at goal
      exact ih (by omega) (fun i l u => up i l (by omega)) (fun i l u => tail i l (by omega)) p
    have a := tail (m+1) (by omega) (by omega)
    have b : Anchor (dot (m+1) (fun i => -v i)) (-v 1) := by rw [negdot]; exact goal.flip
    apply anchor_break low.neg (by omega) hh b (by omega)
    · intro i lo hi
      have := (low.step i lo (by omega)).1
      omega
    · intro i gl hi
      have gn : 1≤g (m+1) := by have := bounds (by omega : 2≤m+1); unfold g; omega
      apply tail_above (h:=0) (by omega) _ gl (by omega) hi
      intro j jl ju
      have := up j jl ju
      omega

/-- At least one correction between h and m is nonpositive. -/
theorem loose_interrupt {h m : Nat} {v : Vec} (path : Path h v)
    (up : ∀ i, 1≤i → i<m → v i-v (i+1)≤1)
    (low : ∀ i, h≤i → i<m → -3≤v i-v (i+1))
    (mid : ∀ i, h<i → i<m → -2≤v i-v (i+1))
    (hm : 19≤m) (hh : 13≤h) (goal : Anchor (dot m v) (v 1))
    (sg : g m≤h+2) (last : 0<v m) :
    ∃ b, h≤b ∧ b<m ∧ g m≤b ∧ v b-v (b+1)≤ -2 ∧
      ∀ j, b<j → j≤m → rho v m j=1 := by
  have gm : g m≤m := by unfold g; omega
  have gn : 1≤g m := by have := bounds (by omega : 2≤m); unfold g; omega
  have fail : ∃ i, g m≤i ∧ i≤m ∧ rho v m i≤0 := by
    apply Classical.byContradiction; intro no
    apply anchor_break path hm hh goal sg (fun i lo hi => up i lo (by omega))
    intro i gl up
    apply Classical.byContradiction; intro z
    exact no ⟨i,gl,up,by omega⟩
  obtain ⟨i,lo,hi,neg⟩ := fail
  obtain ⟨b,lb,ub,bk,pos⟩ := last_bad (rho v m) hi neg
  have bl : b<m := by
    by_cases e : b=m
    · subst b
      have := rho_tail_sum v (Nat.le_refl m) gm
      omega
    omega
  have z := rho_tail_step v bl (by omega)
  have pp := pos (b+1) (by omega) (by omega)
  have bh : h≤b := by
    by_cases e : b<h
    · have := (path.step b (by omega) e).1; omega
    omega
  have a := low b bh bl
  refine ⟨b,bh,bl,by omega,by omega,?_⟩
  intro j l u
  induction l with
  | refl => change rho v m (b+1)=1; omega
  | @step j lj ih =>
    change b+1≤j at lj
    change j+1≤m at u
    have x := ih (by omega)
    have y := rho_tail_step v (by omega : j<m) (by omega)
    have pj := pos (j+1) (by omega) u
    have t := mid j (by omega) (by omega)
    change rho v m (j+1)=1
    omega

/-- Each step after the last interruption is exactly -1. -/
theorem tail_minus {b n : Nat} {v : Vec} (sg : g n≤b)
    (ones : ∀ i, b<i → i≤n → rho v n i=1)
    (i : Nat) (lo : b<i) (hi : i<n) : v i-v (i+1)= -1 := by
  have e := rho_tail_step v hi (by omega)
  rw [ones _ lo (by omega),ones _ (by omega) hi] at e
  omega

/-- A descending tail ending at zero must be identically zero. -/
theorem zero_tail {k m h : Nat} {v : Vec} (hk : 19≤k)
    (hh : 13≤h) (low : Path h v) (gd : g m≤h+1)
    (up : ∀ i, 1≤i → i<m → v i-v (i+1)≤1)
    (tail : ∀ i, k≤i → i<m → v i-v (i+1)≤0)
    (last : v m=0) (goal : Anchor (dot m v) (v 1)) :
    ∀ i, k≤i → i≤m → v i=0 := by
  have neg (i : Nat) (l : k≤i) (u : i≤m) : v i≤0 := by
    have := chain (z:=v) u (fun j a b => by have := tail j (by omega) b; omega)
    omega
  intro i l u
  by_cases lt : v i<0
  · exact False.elim (right_anchor (by omega : 19≤i) u hh low gd up lt
      (fun j a b => neg j (by omega) b) goal)
  have := neg i l u; omega

#print axioms right_anchor
#print axioms loose_interrupt
#print axioms tail_minus
#print axioms zero_tail
end CGGap
