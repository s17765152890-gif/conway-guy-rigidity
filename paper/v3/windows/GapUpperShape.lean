import GapBiasStart
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy JungPersistence

/-
Only the upper step bound is needed. A downward shift at any number
of positions is allowed, and there is no upper bound on the target.
-/
/-- Below the triangular stopping point the path is exactly unchanged.
    Above it all uneliminated entries vanish. -/
theorem upper_cut (v : Vec) {m t : Nat} (up : ∀ i, 1≤i → i<m → v i-v (i+1)≤1)
    (ht : 15≤t) (tm : t≤g m) (bad : rho v m (t-1)≤0)
    (pos : ∀ j, t≤j → j≤m → 0<rho v m j)
    (target : -50≤dot m v) :
    let a := g t-1
    8≤a ∧ a<m ∧ v a<0 ∧ dot a v=dot m v ∧
      ∀ j, a<j → j≤m → v j=w v m t j := by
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
    have := up i (by omega) (by omega)
    dsimp [z]; omega
  have nonpos (i : Nat) (lo : a≤i) (hi : i≤m) : z i≤0 := by
    by_cases e : t≤i
    · dsimp [z]; rw [right_agreement v e hi]; omega
    · exact Int.le_trans (chain (by omega : i≤t-1) (fun j l r => inc j (by omega) r)) edge
  obtain ⟨s,p,left,r,lo,hi,old,newEnd⟩ := jump_in_range (by omega : 3≤t) tm
  change a≤s at left
  have strict : z s<z (s+1) := by
    have := drop_pair v r lo hi old newEnd (by omega) pos
    have := up s (by omega) (by omega)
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
  have equal : dot m z=dot a z := by
    rcases tail_cost z (by omega : a≤m) (fun i l u => nonpos i (by omega) u) with e|cost
    · exact e
    · have := extra_cost (by decide : 10≤10) floor (v:=v) (by
        intro i l u; have := up i l (by omega); split <;> omega) neg
      omega
  have noninc (i : Nat) (lo : a≤i) (hi : i≤m) : dot i z≤dot a z := by
    rcases tail_cost z lo (fun j l u => nonpos j (by omega) (by omega)) with e|cost
    · omega
    · have := dpos (by omega : 1≤a+1); omega
  change 8≤a ∧ a<m ∧ v a<0 ∧ dot a v=dot m v ∧ _
  refine ⟨floor,by omega,neg,by omega,?_⟩
  intro j lo hi
  change a<j at lo
  have h := nonpos j (by omega) hi
  have e : z j=0 := by
    have lower : dot a z≤dot j z := by
      rcases tail_cost z hi (fun i l u => nonpos i (by omega) u) with e|cost
      · omega
      · have := dpos (by omega : 1≤j+1); omega
    have u := noninc (j-1) (by omega) (by omega)
    by_cases ne : z j<0
    · have prod := prod_le (by omega : 1≤j) (show z j≤ -1 by omega)
      rw [Int.neg_one_mul] at prod
      have := dpos (by omega : 1≤j)
      have plus := dot_step z (j-1)
      rw [show j-1+1=j by omega] at plus
      omega
    · omega
  dsimp [z] at e; omega

/-- A double jump in the active front cannot lie strictly to the right of
    the cut because the entire remaining tail there agrees with v. -/
theorem upper_shape {m t : Nat} {v : Vec} (up : ∀ i, 1≤i → i<m → v i-v (i+1)≤1)
    (ht : 15≤t) (tm : t≤g m) (bad : rho v m (t-1)≤0)
    (pos : ∀ j, t≤j → j≤m → 0<rho v m j)
    (target : -50≤dot m v) :
    ∃ p, 4≤p ∧ t=T (p+1)+1 ∧ v (T p)<0 ∧ dot (T p) v=dot m v ∧
      (∀ j, T p<j → j≤m → v j=w v m t j) := by
  obtain ⟨floor,hm,neg,eq,same⟩ := upper_cut v up ht tm bad pos target
  let k := b t
  have big : 5≤k := by
    have base : cgR 15=6 := by decide
    have bnd := cgR_mono (by decide : 2≤15) ht
    unfold k b; rw [if_neg (by omega : ¬t<2)]; omega
  let p := k-1
  have a : k=p+1 := by dsimp [p]; omega
  have blk := (triangular_block (by omega : 1≤k) (i:=t)).mp (show b t=k from rfl)
  change T p+2≤t ∧ t≤T k+1 at blk
  have gval : g t=t-k := rfl
  have endT : t=T k+1 := by
    by_cases endpt : t=T k+1
    · exact endpt
    have on : t≤g m := tm
    have gp : g (T k+2) = T p+1 := by
      rw [a]; exact g_block p 0 (by omega)
    have mp : T k+2≤m := by
      by_cases e : T k+2≤m
      · exact e
      · have := mono (show m≤T k+2 by omega); omega
    have ca := c_tri (by omega : 1≤p)
    rw [←a] at ca
    have cb : c (T p+1)=T k+2 := by rw [a]; exact c_interior p 0 (by omega)
    have diff := drop_pair v (by omega : T p+1<t) (by omega : t<T k+2) mp
      (by omega : c (T p)=T k+2-2) cb (by omega) pos
    have un := tri_lower (by omega : 2≤p)
    have st := up (T p) (by omega) (by omega : T p<m)
    have tk := tri_step p
    rw [← a] at tk
    rw [same (T p) (by omega) (by omega),same (T p+1) (by omega) (by omega)] at st
    omega
  have tp := tri_step p
  rw [←a] at tp
  have ta : g t-1=T p := by omega
  rw [ta] at neg eq same
  exact ⟨p,by omega,by rwa [← a],neg,eq,same⟩

#print axioms upper_cut
#print axioms upper_shape
end CGGap
