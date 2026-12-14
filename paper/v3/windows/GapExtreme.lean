import GapBias
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

theorem anchor_wide_stop {m h t e : Nat} {v : Vec} (hv : Wide m h v)
    (ht : 15≤t) (tm : t≤g m) (th : g t≤h)
    (ce : c h=e) (ce' : c (h+1)=e+2) (te : t≤e) (range : e+2≤m)
    (bad : rho v m (t-1)≤0) (pos : ∀ j, t≤j → j≤m → 0<rho v m j)
    (goal : Anchor (dot m v) (v 1)) : False := by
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
    have s := (hv.step i (by omega) (by omega)).2
    by_cases except : i=h
    · subst i
      rw [if_pos rfl] at s
      have drop := drop_pair v (by omega : h+1<t) (by omega : t<e+2) range
        (by rw [ce]; omega) ce' (by omega) pos
      dsimp [z]; omega
    rw [if_neg except] at s
    have := front_fall v tm (by unfold a at lo; omega : g t≤i+1) (by omega) pos
    dsimp [z]; omega
  have nonpos (i : Nat) (lo : a≤i) (hi : i≤m) : z i≤0 := by
    by_cases e : t≤i
    · dsimp [z]; rw [right_agreement v e hi]; omega
    · exact Int.le_trans (chain (by omega : i≤t-1) (fun j l r => inc j (by omega) r)) edge
  have small := hv.restrict (by omega : a≤h) (by omega)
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
  apply anchor_path a v floor small
  suffices e : dot a v=dot m v by rwa [e]
  have lim := goal.lim
  by_cases neg : v a<0
  · rcases tail_cost z (by omega : a≤m) (fun i l u => nonpos i (by omega) u) with e'|cost
    · omega
    · have := big_cost small floor neg
      omega
  have flat (i : Nat) (l : a<i) (u : i≤m) : z i=0 := by
    by_cases right : t≤i
    · dsimp [z]; rw [right_agreement v right u]; omega
    have left := chain (z:=z) (by omega : a≤i) (fun j lo hi => inc j lo (by omega))
    have := nonpos i (by omega) u
    rw [same a (by omega)] at left
    omega
  have exact_cut : dot m z=dot a z := by
    unfold dot
    have te : total (fun j => z j*d j) m =
        total (fun j => if j≤a then z j*d j else 0) m := by
      apply total_congr
      intro j _ u
      by_cases early : j≤a
      · simp [early]
      simp [early,flat _ (by omega) u]
    rw [te,cut,Nat.min_eq_right (by omega : a≤m)]
  omega


/-- When the last height is negative, reflection creates one downward
step of size at most two. At L+3 both children L+1,L+2 are available. -/
theorem final_down {r : Nat} {v : Vec} (hr : 6≤r)
    (s : Wide (L r+3) (K r) v) (last : 0<v (L r+3))
    (goal : Anchor (dot (L r+3) v) (v 1)) : False := by
  obtain ⟨h,_,_,_,_⟩ := boundaries hr
  obtain ⟨_,k,l⟩ := sizes (by omega : 5≤r)
  have end_g : g (L r+3)=K r+2 := g_block r 1 (by omega)
  have kg : g (K r+2)=H r+1 := by
    have a := g_block (r-1) 0 (by omega)
    rw [Nat.sub_add_cancel (by omega : 1≤r)] at a
    exact a
  have cK : c (K r)=L r := c_tri (by omega)
  have cK' : c (K r+1)=L r+2 := c_interior r 0 (by omega)
  by_cases bad : ∃ i, 14≤i ∧ i≤L r+3 ∧ rho v (L r+3) i≤0
  · obtain ⟨i,lo,hi,neg⟩ := bad
    obtain ⟨b,lb,ub,bk,pos⟩ := last_bad (rho v (L r+3)) hi neg
    have bg : b<g (L r+3) := by
      by_cases a : g (L r+3)≤b
      · have := wide_tail s last (by omega) ub a; omega
      omega
    have upper := mono (by omega : b+1≤K r+2)
    exact anchor_wide_stop s (by omega : 15≤b+1) bg (by omega) cK cK'
      (by omega) (by omega) bk pos goal
  · apply low_anchor (s.restrict (Nat.le_refl _) (by omega)) (by omega) (by omega) goal
    intro i lo hi
    apply Classical.byContradiction; intro no
    exact bad ⟨i,lo,hi,by omega⟩

/-- The full endpoint range is allowed for the two single-entry tests. -/
theorem singles_path {r n : Nat} {v : Vec} (hr : 6≤r) (s : Stair (K r) n v)
    (kn : K r<n) (end_ : n≤L r+3)
    (regular : ∀ j, K r<j → j<n → -1≤v j-v (j+1))
    (exceptional : -2≤v (K r)-v (K r+1))
    (goal : Root (dot n v) (v 1)) : False := by
  by_cases p : v n<0
  · by_cases e : n≤L r+2
    · have z : g (L r+2)=K r+1 := g_block r 0 (by omega)
      have := mono e
      exact stair_exclusion hr s (by omega) (by omega) goal
    rw [show n=L r+3 by omega] at s kn regular goal p
    apply final_down (v:=fun i => -v i) hr _ (by change 0< -v (L r+3); omega) (by rw [negdot]; exact goal.up.flip)
    refine ⟨s.path.neg.fixed,s.path.neg.bias,?_⟩
    intro i lo hi
    have u := s.up i lo hi
    by_cases eq : i=K r
    · subst i; rw [if_pos rfl]; omega
    rw [if_neg eq]
    by_cases left : i<K r
    · have := (s.path.step i lo left).1; omega
    have := regular i (by omega) hi; omega
  exact single_exception hr s kn end_ regular (by omega) goal

#print axioms anchor_wide_stop
#print axioms final_down
#print axioms singles_path
end CGGap
