import GapAnchor
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

/-- For this cut, only a short initial segment needs both step bounds.
The front up to the stopping point only needs the upper bound. -/
theorem anchor_cut (v : Vec) {m t h : Nat} (hv : Path h v) (sg : g m≤h+2)
    (step : ∀ i, 1≤i → i+1<g m → v i-v (i+1)≤1)
    (ht : 15≤t) (tm : t≤g m) (bad : rho v m (t-1)≤0)
    (pos : ∀ j, t≤j → j≤m → 0<rho v m j)
    (target : Anchor (dot m v) (v 1)) :
    ∃ a, 8≤a ∧ a<m ∧ a≤h ∧ dot a v=dot m v := by
  have small := target.lim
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
  refine ⟨a,floor,by omega,ah,?_⟩
  rcases tail_cost z (by omega : a≤m) (fun i l u => nonpos i (by omega) u) with e|cost
  · omega
  · have := big_cost (hv.restrict ah) floor neg
    omega

theorem anchor_lower {m : Nat} {v : Vec} (hm : 19≤m) (hv : Path m v)
    (goal : Anchor (dot m v) (v 1)) (last : 0<v m) :
    ∃ a, 8≤a ∧ a<m ∧ dot a v=dot m v := by
  by_cases bad : ∃ i, 14≤i ∧ i≤m ∧ rho v m i≤0
  · obtain ⟨i,lo,hi,neg⟩ := bad
    obtain ⟨k,l,u,bk,pos⟩ := last_bad (rho v m) hi neg
    have kg : k<g m := by
      by_cases e : g m≤k
      · have := tail_pos v hv last (by omega) u e; omega
      · omega
    have gm : g m≤m := by unfold g; omega
    obtain ⟨a,lo,lt,_,w⟩ := anchor_cut v hv (by omega)
      (fun i li ui => (hv.step i li (by omega)).2) (by omega : 15≤k+1) kg bk pos goal
    exact ⟨a,lo,lt,w⟩
  · exfalso
    apply low_anchor hv hm (by omega) goal
    intro i lo hi
    apply Classical.byContradiction; intro no
    exact bad ⟨i,lo,hi,by omega⟩

theorem anchor_path (m : Nat) (v : Vec) (h : 8≤m) (hv : Path m v)
    (target : Anchor (dot m v) (v 1)) : False := by
  induction m using Nat.strongRecOn generalizing v with
  | ind m ih =>
    by_cases sm : m<19
    · exact anchor_short h sm hv target
    by_cases zero : v m=0
    · have e : dot m v=dot (m-1) v := by
        have eq := dot_step v (m-1)
        rw [show m-1+1=m by omega,zero,Int.zero_mul,Int.add_zero] at eq
        exact eq
      exact ih (m-1) (by omega) v (by omega) (hv.restrict (by omega)) (by rwa [←e])
    by_cases hp : 0<v m
    · obtain ⟨a,ha,l,e⟩ := anchor_lower (by omega) hv target hp
      exact ih a l v ha (hv.restrict (by omega)) (by rwa [e])
    · have t : Anchor (dot m (fun i => -v i)) (-v 1) := by rw [negdot]; exact target.flip
      obtain ⟨a,ha,l,e⟩ := anchor_lower (by omega) hv.neg t (by omega)
      exact ih a l _ ha (hv.neg.restrict (by omega)) (by rw [e]; exact t)

/-- Any exceptional step in a signed solution has to break positivity
in the terminal window. -/
theorem anchor_break {m h : Nat} {v : Vec} (hv : Path h v)
    (hm : 19≤m) (hh : 13≤h) (goal : Anchor (dot m v) (v 1))
    (sg : g m≤h+2) (step : ∀ i, 1≤i → i+1<g m → v i-v (i+1)≤1)
    (tail : ∀ i, g m≤i → i≤m → 0<rho v m i) : False := by
  by_cases bad : ∃ i, 14≤i ∧ i≤m ∧ rho v m i≤0
  · obtain ⟨i,lo,hi,neg⟩ := bad
    obtain ⟨k,l,u,bk,pos⟩ := last_bad (rho v m) hi neg
    have kg : k<g m := by
      by_cases e : g m≤k
      · have := tail k e u; omega
      · omega
    obtain ⟨a,lo,_,ah,w⟩ := anchor_cut v hv sg step (by omega : 15≤k+1) kg bk pos goal
    exact anchor_path _ _ lo (hv.restrict ah) (by rwa [w])
  · apply low_anchor hv hm hh goal
    intro i lo hi
    apply Classical.byContradiction; intro no
    exact bad ⟨i,lo,hi,by omega⟩


#print axioms anchor_cut
#print axioms anchor_path
#print axioms anchor_break
end CGGap
