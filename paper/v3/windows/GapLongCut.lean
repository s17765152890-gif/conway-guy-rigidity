import GapSide
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

/-- A front may cut just after the first or second child of h.
When only the second child is available, a positive residual step is
exactly 1, so the prefix to h+1 is an ordinary forbidden path. -/
theorem long_cut {m h t e : Nat} {v : Vec} (lo : 10≤h) (ht : 15≤t) (tm : t≤g m)
    (ce : c h=e) (ce' : c (h+1)=e+2) (range : e+2≤m)
    (init : Path h v)
    (up : ∀ j, 1≤j → j<m → v j-v (j+1)≤(if j=h then 2 else 1))
    (bad : rho v m (t-1)≤0) (pos : ∀ j, t≤j → j≤m → 0<rho v m j)
    (goal : Anchor (dot m v) (v 1)) :
    ∃ a, 8≤a ∧ a<m ∧ dot a v=dot m v := by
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

  have finish (i : Nat) (l : t≤i) (u : i≤m) : z i=0 := by
    dsimp [z]; rw [right_agreement v l u]; omega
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

  have lim : -50≤dot m z := by rw [eq]; exact goal.lim.1
  have reg (i : Nat) (l : a≤i) (u : i<t-1) (ne : i≠h) : z i≤z (i+1) := by
    have s := up i (by omega) (by omega)
    rw [if_neg ne] at s
    have := front_fall v tm (by unfold a at l; omega : g t≤i+1) (by omega) pos
    dsimp [z]; omega
  by_cases pass : ∀ i, a≤i → i<t-1 → z i≤z (i+1)
  · have cost : z a<0 → dot a z-d (a+1)< -50 := by
      rw [same a (by omega),ea]
      exact extra_cost lo floor (fun i x y => up i x (by omega))
    have := exact_front ha.2 mt pass edge finish lim cost
    exact ⟨a,floor,by omega,by omega⟩
  have lh : a≤h ∧ h<t-1 ∧ z (h+1)<z h := by
    apply Classical.byContradiction; intro x
    apply pass
    intro i l u
    by_cases ne : i=h
    · subst i; omega
    exact reg i l u ne
  have but : e+2≤t := by
    by_cases early : t<e+2
    · have dp := drop_pair v (by omega : h+1<t) early range
        (by rw [ce]; omega : c h=e+2-2) ce' (by omega) pos
      have s := up h (by omega) (by omega)
      rw [if_pos rfl] at s
      unfold z at lh; omega
    omega
  have at_h : a=h := by
    have e0 : e<t := by omega
    have next : h<g t := by
      by_cases p : g t≤h
      · have := max_iff.mpr p; omega
      omega
    unfold a at *; omega
  have one : z h-z (h+1)=1 := by
    have s := up h (by omega) (by omega)
    rw [if_pos rfl] at s
    have := front_fall v tm (by unfold a at at_h; omega : g t≤h+1) (by omega : h+1<t) pos
    unfold z at lh ⊢; omega
  have pre : Path (h+1) z := by
    refine ⟨by rw [same _ (by omega)]; exact init.bias,?_,?_⟩
    · rw [same _ (by omega),same _ (by omega),init.fixed]
    intro i l u
    by_cases hit : i=h
    · subst i; rw [one]; exact ⟨by decide,by decide⟩
    rw [same i (by omega),same (i+1) (by omega)]
    exact init.step _ l (by omega)
  have cut := exact_front (z:=z) (by omega : h+1<t) mt
    (fun i x y => reg i (by omega) y (by omega)) edge finish lim
    (big_cost pre (by omega))
  have nope : Anchor (dot (h+1) z) (z 1) := by rw [cut,eq,same 1 (by omega)]; exact goal
  exact False.elim (anchor_path _ _ (by omega) pre nope)

#print axioms long_cut
end CGGap
