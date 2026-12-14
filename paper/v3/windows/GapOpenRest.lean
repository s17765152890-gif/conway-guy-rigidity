import GapShortSign
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

theorem open_break {h m : Nat} {v : Vec} (path : Path h v)
    (up : ∀ i, 1≤i → i<m → v i-v (i+1)≤1)
    (hm : 19≤m) (hh : 13≤h) (goal : Anchor (dot m v) (v 1))
    (sg : g m≤h+2) (last : 0<v m) :
    ∃ b, h≤b ∧ b<m ∧ g m≤b ∧ v b-v (b+1)≤ -2 ∧
      rho v m b≤0 ∧ ∀ j, b<j → j≤m → 0<rho v m j := by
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
  exact ⟨b,bh,bl,by omega,by omega,bk,pos⟩

theorem rest_dot {m k : Nat} (v : Vec) (lt : k<m) (lo : 2≤k) :
    dot k (rest v m k)=dot m v := by
    have eq : dot m (rest v m k)=dot m v := by
      have lin : dot m (rest v m k)=dot m v+(-1)*dot m (w v m (k+1)) := by
        unfold dot
        rw [← total_lin]
        apply total_congr
        intro j _ _
        simp [rest,Int.add_mul,Int.sub_eq_add_neg,Int.neg_mul]
      rw [lin,w_dot v m (k+1) (by omega)]; simp
    have tr : dot m (rest v m k)=dot k (rest v m k) := by
      unfold dot
      have z : total (fun j => rest v m k j*d j) m =
          total (fun j => if j≤k then rest v m k j*d j else 0) m := by
        apply total_congr
        intro j hj up
        by_cases e : j≤k
        · rw [if_pos e]
        rw [if_neg e,rest,right_agreement v (by omega : k+1≤j) up]; simp
      rw [z,cut,Nat.min_eq_right (by omega : k≤m)]
    omega

theorem rest_fixed {a b n : Nat} {v : Vec} (ha : 3≤a) (le : a<g (b+1))
    (p : Path a v) : Path a (rest v n b) ∧ rest v n b 1=v 1 := by
  have same (i : Nat) (h : i≤a) : rest v n b i=v i := by
    rw [rest,front_zero v (by omega),Int.sub_zero]
  refine ⟨⟨?_,?_,?_⟩,same 1 (by omega)⟩
  · rw [same 1 (by omega)]; exact p.bias
  · rw [same 2 (by omega),same 3 (by omega),p.fixed]
  · intro i l u
    rw [same i (by omega),same (i+1) (by omega)]
    exact p.step i l u

theorem strict_fall {b n i : Nat} {v : Vec} (lt : b<n)
    (lo : g (b+1)≤i+1) (hi : i<b) (endp : i<g n)
    (pos : ∀ j, b<j → j≤n → 0<rho v n j) :
    w v n (b+1) (i+1)<w v n (b+1) i := by
  have hi' : c i<n := by
    by_cases e : n≤c i
    · have := max_iff.mp e; omega
    · omega
  have low := max_iff.mpr lo
  have inc := c_inc i
  rw [below_front v n (b+1) (i+1) (by omega),below_front v n (b+1) i (by omega)]
  simp only [Nat.add_sub_cancel,Nat.min_eq_left (show b≤min n (c (i+1)) by omega),
    Nat.min_eq_right (show c i≤n by omega)]
  by_cases e : b≤c i
  · rw [Nat.min_eq_left e]
    have := sum_inc (rho v n) (by omega : c i<min n (c (i+1)))
      (fun j a d => pos j (by omega) (by omega))
    omega
  · rw [Nat.min_eq_right (by omega : c i≤b)]
    have := sum_inc (rho v n) (by omega : b<min n (c (i+1)))
      (fun j a d => pos j (by omega) (by omega))
    omega

theorem rest_change {b n i : Nat} {v : Vec} (lt : b<n)
    (pos : ∀ j, b<j → j≤n → 0<rho v n j) (hi : i<b) :
    let diff := rest v n b i-rest v n b (i+1)
    diff≤v i-v (i+1) ∧
    (g (b+1)≤i+1 → i<g n → diff<v i-v (i+1)) ∧
    (g n≤i → diff=v i-v (i+1)) := by
  dsimp only [rest]
  by_cases e : g n≤i
  · have a := max_iff.mpr e
    have a' := max_iff.mpr (show g n≤i+1 by omega)
    rw [below_front v n (b+1) (i+1) (by omega),below_front v n (b+1) i (by omega),
      Nat.min_eq_left a,Nat.min_eq_left a']
    omega
  by_cases d : g (b+1)≤i+1
  · have := strict_fall lt d hi (by omega) pos
    omega
  rw [front_zero v (by omega : i<g (b+1)),front_zero v (by omega : i+1<g (b+1))]
  omega

#print axioms open_break
#print axioms rest_dot
#print axioms rest_fixed
#print axioms strict_fall
#print axioms rest_change
end CGGap
