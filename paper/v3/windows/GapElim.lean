import GapBase
import GapFront
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

/-- Adaptation of the sign-change argument of Bohman §2, with a nonzero
target and a free starting height. The cut is inside the unaffected prefix. -/
theorem cut_back (v : Vec) {m t : Nat} (hv : Path m v)
    (ht : 15≤t) (tm : t≤g m) (bad : rho v m (t-1)≤0)
    (pos : ∀ j, t≤j → j≤m → 0<rho v m j)
    (target : dot m v=50 ∨ dot m v= -50) :
    ∃ a, 8≤a ∧ a<m ∧ v a < 0 ∧ dot a v=dot m v := by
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
  refine ⟨a,floor,by omega,neg,?_⟩
  rcases tail_cost z (by omega : a≤m) (fun i l u => nonpos i (by omega) u) with e|cost
  · omega
  · have := big_cost (hv.restrict (by omega : a≤m)) floor neg
    omega

theorem tail_pos (v : Vec) {m i : Nat} (hv : Path m v) (hm : 0<v m)
    (hl : 1≤i) (hi : i≤m) (hg : g m≤i) : 0<rho v m i := by
  by_cases e : i=m
  · subst i
    have eq := rho_tail_sum v (Nat.le_refl m) hg
    omega
  · have pos := tail_pos v hv hm (by omega) (by omega : i+1≤m) (by omega : g m≤i+1)
    have rise := (hv.step i hl (by omega)).1
    rw [rho_tail_step v (by omega : i<m) hg]
    omega
termination_by m-i

theorem reduce_pos {v : Vec} {m : Nat} (hm : 19≤m) (hv : Path m v)
    (target : dot m v=50 ∨ dot m v= -50) (hp : 0<v m) :
    ∃ a, 8≤a ∧ a<m ∧ v a < 0 ∧ dot a v=dot m v := by
  by_cases bad : ∃ i, 14≤i ∧ i≤m ∧ rho v m i≤0
  · obtain ⟨i,lo,hi,neg⟩ := bad
    obtain ⟨k,l,u,bk,pos⟩ := last_bad (rho v m) hi neg
    have kg : k<g m := by
      by_cases e : g m≤k
      · have := tail_pos v hv hp (by omega) u e; omega
      · omega
    exact cut_back v (t:=k+1) hv (by omega) kg bk pos target
  · exfalso
    apply pos_excluded hm hv target
    intro i l u
    by_cases h : 0<rho v m i
    · exact h
    · exact False.elim (bad ⟨i,l,u,by omega⟩)

/-- A pinned path starting at one of the five even heights cannot hit ±50. -/
theorem path_gap (m : Nat) (v : Vec) (h : 8≤m) (hv : Path m v)
    (target : dot m v=50 ∨ dot m v= -50) : False := by
  induction m using Nat.strongRecOn generalizing v with
  | ind m ih =>
    by_cases sm : m<19
    · exact short_gap h sm hv target
    by_cases zero : v m=0
    · have e : dot m v=dot (m-1) v := by
        have eq := dot_step v (m-1)
        rw [show m-1+1=m by omega,zero,Int.zero_mul,Int.add_zero] at eq
        exact eq
      exact ih (m-1) (by omega) v (by omega) (hv.restrict (by omega)) (by rwa [←e])
    by_cases hp : 0<v m
    · obtain ⟨a,ha,l,_,e⟩ := reduce_pos (by omega) hv target hp
      exact ih a l v ha (hv.restrict (by omega)) (by rwa [e])
    · have target' : dot m (fun i => -v i)=50 ∨ dot m (fun i => -v i)= -50 := by
        rw [negdot]; omega
      obtain ⟨a,ha,l,_,e⟩ := reduce_pos (by omega) hv.neg target' (by omega)
      exact ih a l _ ha (hv.neg.restrict (by omega)) (by rwa [e])

#print axioms cut_back
#print axioms path_gap
end CGGap
