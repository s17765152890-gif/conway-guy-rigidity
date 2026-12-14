import GapOriginal
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

/-- For this cut, only a short initial segment needs both step bounds.
The front up to the stopping point only needs the upper bound. -/
theorem cut_before (v : Vec) {m t h : Nat} (hv : Path h v) (sg : g m≤h+2)
    (step : ∀ i, 1≤i → i+1<g m → v i-v (i+1)≤1)
    (ht : 15≤t) (tm : t≤g m) (bad : rho v m (t-1)≤0)
    (pos : ∀ j, t≤j → j≤m → 0<rho v m j)
    (target : dot m v=50 ∨ dot m v= -50) :
    False := by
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
    have := step i (by omega) (by omega)
    dsimp [z]; omega
  have nonpos (i : Nat) (lo : a≤i) (hi : i≤m) : z i≤0 := by
    by_cases e : t≤i
    · dsimp [z]; rw [right_agreement v e hi]; omega
    · exact Int.le_trans (chain (by omega : i≤t-1) (fun j l r => inc j (by omega) r)) edge
  obtain ⟨s,p,left,r,lo,hi,old,newEnd⟩ := jump_in_range (by omega : 3≤t) tm
  change a≤s at left
  have strict : z s<z (s+1) := by
    have := drop_pair v r lo hi old newEnd (by omega) pos
    have := step s (by omega) (by omega)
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
  have ah : a≤h := by unfold a g; omega
  apply path_gap _ _ floor (hv.restrict ah)
  rcases tail_cost z (by omega : a≤m) (fun i l u => nonpos i (by omega) u) with e|cost
  · omega
  · have := big_cost (hv.restrict ah) floor neg
    omega

theorem low_positive {m h : Nat} {v : Vec} (hv : Path h v)
    (hm : 19≤m) (hh : 13≤h) (goal : dot m v=50 ∨ dot m v= -50)
    (pos : ∀ i, 14≤i → i≤m → 0<rho v m i) : False := by
  have low := hv.restrict hh
  obtain ⟨fr,first⟩ := frame hm (show Free 13 v from ⟨low.fixed,low.step⟩)
  have z := hv.bias
  rw [first] at z
  have e : rho v m 1=50 ∨ rho v m 1= -50 := by rw [first_rho v (by omega)]; exact goal
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12⟩ := fr
  refine low_test e z a1 a2 a3 a4 a5 a6 a7 ?_ ?_ ?_ ?_ ?_
  · have := pos 14 (by decide) (by omega); omega
  · have := pos 15 (by decide) (by omega); omega
  · have := pos 16 (by decide) (by omega); have := pos 17 (by decide) (by omega); omega
  · have := pos 18 (by decide) (by omega); omega
  · have := pos 19 (by decide) (by omega); omega


/-- Any exceptional step in a signed solution has to break positivity
in the terminal window. -/
theorem forced_break {m h : Nat} {v : Vec} (hv : Path h v)
    (hm : 19≤m) (hh : 13≤h) (goal : dot m v=50 ∨ dot m v= -50)
    (sg : g m≤h+2) (step : ∀ i, 1≤i → i+1<g m → v i-v (i+1)≤1)
    (tail : ∀ i, g m≤i → i≤m → 0<rho v m i) : False := by
  by_cases bad : ∃ i, 14≤i ∧ i≤m ∧ rho v m i≤0
  · obtain ⟨i,lo,hi,neg⟩ := bad
    obtain ⟨k,l,u,bk,pos⟩ := last_bad (rho v m) hi neg
    have kg : k<g m := by
      by_cases e : g m≤k
      · have := tail k e u; omega
      · omega
    exact cut_before v hv sg step (by omega : 15≤k+1) kg bk pos goal
  · apply low_positive hv hm hh goal
    intro i lo hi
    apply Classical.byContradiction; intro no
    exact bad ⟨i,lo,hi,by omega⟩

theorem tail_above {m h i : Nat} {v : Vec} (last : 0<v m)
    (st : ∀ j, h<j → j<m → -1≤v j-v (j+1))
    (hg : g m≤i) (hi : h<i) (up : i≤m) : 0<rho v m i := by
  by_cases e : i=m
  · subst i
    have eq := rho_tail_sum v (Nat.le_refl m) hg
    omega
  have pos := tail_above last st (by omega : g m≤i+1) (by omega) (by omega)
  have st0 := st i hi (by omega)
  rw [rho_tail_step v (by omega : i<m) hg]
  omega
termination_by m-i

/-- At a break, the exceptional step has size at least two and the next
correction equals one. Hence the entire terminal row is determined. -/
theorem broken_row {m h : Nat} {v : Vec} (hv : Path h v)
    (hm : 19≤m) (hh : 13≤h) (goal : dot m v=50 ∨ dot m v= -50)
    (sg : g m≤h+2) (step : ∀ i, 1≤i → i+1<g m → v i-v (i+1)≤1)
    (last : 0<v m) (lt : h<m) (st : ∀ j, h<j → j<m → -1≤v j-v (j+1))
    (exc : -3≤v h-v (h+1)) :
    g m≤h ∧ v h-v (h+1)≤ -2 ∧ rho v m (h+1)=1 := by
  have neg : ¬∀ i, g m≤i → i≤m → 0<rho v m i :=
    forced_break hv hm hh goal sg step
  have low : g m≤h := by
    apply Classical.byContradiction; intro no
    exact neg (fun i a b => tail_above last st a (by omega) b)
  have mid : rho v m h≤0 := by
    apply Classical.byContradiction; intro no
    apply neg
    intro i a b
    by_cases hi : h<i
    · exact tail_above last st a hi b
    let rec aux (k : Nat) (lk : g m≤k) (uk : k≤h) : 0<rho v m k := by
      by_cases e : k=h
      · subst k; omega
      have ind := aux (k+1) (by omega) (by omega)
      have gn : 1≤g m := by have := bounds (by omega : 2≤m); unfold g; omega
      have s := (hv.step k (by omega) (by omega)).1
      rw [rho_tail_step v (by omega : k<m) lk]
      omega
    termination_by h-k
    exact aux i a (by omega)
  have eq := rho_tail_step v lt low
  have p := tail_above last st (by omega : g m≤h+1) (by omega) (by omega)
  omega

#print axioms cut_before
#print axioms forced_break
#print axioms broken_row
end CGGap
