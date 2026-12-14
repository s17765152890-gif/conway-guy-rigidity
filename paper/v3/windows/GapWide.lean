import GapABC
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

/-- A single positive excess at H is allowed. No other step is relaxed. -/
structure Wide (m h : Nat) (v : Vec) : Prop where
  fixed : v 2=v 3
  band : Band (v 1)
  step : ∀ i, 1≤i → i<m → -1≤v i-v (i+1) ∧ v i-v (i+1)≤(if i=h then 2 else 1)

theorem Wide.restrict {m h j : Nat} {v : Vec} (hv : Wide m h v)
    (hj : j≤h) (hm : j≤m) : Path j v := by
  refine ⟨hv.band,hv.fixed,?_⟩
  intro i lo hi
  have p := hv.step i lo (by omega)
  rw [if_neg (by omega : i≠h)] at p
  exact p

theorem wide_positive {m h : Nat} {v : Vec} (hv : Wide m h v)
    (hm : 19≤m) (hh : 13≤h) (goal : dot m v=50 ∨ dot m v= -50)
    (pos : ∀ i, 14≤i → i≤m → 0<rho v m i) : False := by
  have low := hv.restrict hh (by omega)
  obtain ⟨fr,first⟩ := frame hm (show Free 13 v from ⟨low.fixed,low.step⟩)
  have z := hv.band
  rw [first] at z
  have e : rho v m 1=50 ∨ rho v m 1= -50 := by rw [first_rho v (by omega)]; exact goal
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12⟩ := fr
  refine low_test e z a1 a2 a3 a4 a5 a6 a7 ?_ ?_ ?_ ?_ ?_
  · have := pos 14 (by decide) (by omega); omega
  · have := pos 15 (by decide) (by omega); omega
  · have := pos 16 (by decide) (by omega); have := pos 17 (by decide) (by omega); omega
  · have := pos 18 (by decide) (by omega); omega
  · have := pos 19 (by decide) (by omega); omega

theorem wide_tail {m h i : Nat} {v : Vec} (hv : Wide m h v) (hm : 0<v m)
    (hl : 1≤i) (hi : i≤m) (hg : g m≤i) : 0<rho v m i := by
  by_cases e : i=m
  · subst i
    have eq := rho_tail_sum v (Nat.le_refl m) hg
    omega
  have pos := wide_tail hv hm (by omega) (by omega : i+1≤m) (by omega)
  have rise := (hv.step i hl (by omega)).1
  rw [rho_tail_step v (by omega : i<m) hg]
  omega
termination_by m-i

theorem boundaries {r : Nat} (hr : 6≤r) :
    15≤H r ∧ g (L r)=K r ∧ g (K r)=H r ∧
    c (H r)=K r ∧ c (H r+1)=K r+2 := by
  have a := tri_step r
  have b := tri_step (r-1)
  rw [Nat.sub_add_cancel (by omega : 1≤r)] at b
  have h := tri_mono (by omega : 5≤r-1)
  change 15≤T (r-1) at h
  have gT (p : Nat) (hp : 2≤p) : g (T (p+1))=T p := by
    have y := tri_step p
    have t := tri_step (p-1)
    rw [Nat.sub_add_cancel (by omega : 1≤p)] at t
    have e := g_block (p-1) (p-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1≤p),
        show T p+2+(p-1)=T (p+1) by omega] at e
    omega
  have gh := gT (r-1) (by omega)
  have ca := c_tri (by omega : 1≤r-1)
  have cb := c_interior (r-1) 0 (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤r)] at gh ca cb
  exact ⟨h,gT r (by omega),gh,ca,cb⟩

/-- Here the double jump can be spent on the exceptional step. A zero
left endpoint forces the entire nondecreasing nonpositive front to vanish. -/
theorem wide_stop {m h t e : Nat} {v : Vec} (hv : Wide m h v)
    (ht : 15≤t) (tm : t≤g m) (th : g t≤h)
    (ce : c h=e) (ce' : c (h+1)=e+2) (te : t≤e) (range : e+2≤m)
    (bad : rho v m (t-1)≤0) (pos : ∀ j, t≤j → j≤m → 0<rho v m j)
    (goal : dot m v=50 ∨ dot m v= -50) : False := by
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
  apply path_gap a v floor small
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

theorem wide_gap {r : Nat} {v : Vec} (hr : 6≤r) (hv : Wide (L r) (H r) v)
    (last : 0<v (L r)) (goal : dot (L r) v=50 ∨ dot (L r) v= -50) : False := by
  obtain ⟨h,gL,gK,cH,cH'⟩ := boundaries hr
  obtain ⟨_,k,l⟩ := sizes (by omega : 5≤r)
  by_cases bad : ∃ i, 14≤i ∧ i≤L r ∧ rho v (L r) i≤0
  · obtain ⟨i,lo,hi,neg⟩ := bad
    obtain ⟨b,lb,ub,bk,pos⟩ := last_bad (rho v (L r)) hi neg
    have bK : b<K r := by
      by_cases high : g (L r)≤b
      · have := wide_tail hv last (by omega) ub high; omega
      · omega
    have upper := mono (by omega : b+1≤K r)
    exact wide_stop hv (by omega : 15≤b+1) (by omega) (by omega) cH cH'
      (by omega) (by omega) bk pos goal
  · apply wide_positive hv (by omega) (by omega) goal
    intro i lo hi
    apply Classical.byContradiction; intro no
    exact bad ⟨i,lo,hi,by omega⟩

#print axioms boundaries
#print axioms wide_positive
#print axioms wide_tail
#print axioms wide_stop
#print axioms wide_gap
end CGGap
