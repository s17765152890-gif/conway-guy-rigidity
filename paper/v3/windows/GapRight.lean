import GapStair
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

/-- The last nonzero value at or after k must be negative. Its front
ends before the first disturbed step. -/
theorem right_impossible {k m h : Nat} {v : Vec} (hk : 19≤k) (km : k≤m)
    (hh : 13≤h) (low : Path h v) (gd : g m≤h+1)
    (up : ∀ i, 1≤i → i<m → v i-v (i+1)≤1)
    (head : v k<0) (tail : ∀ i, k≤i → i≤m → v i≤0) (goal : Root (dot m v) (v 1)) : False := by
  induction km with
  | refl =>
    have b : Anchor (dot k (fun i => -v i)) (-v 1) := by rw [negdot]; exact goal.up.flip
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
      have p : Root (dot m v) (v 1) := by
        change Root (dot (m+1) v) (v 1) at goal
        rwa [dot_step,e,Int.zero_mul,Int.add_zero] at goal
      exact ih (by omega) (fun i l u => up i l (by omega)) (fun i l u => tail i l (by omega)) p
    have a := tail (m+1) (by omega) (by omega)
    have b : Anchor (dot (m+1) (fun i => -v i)) (-v 1) := by rw [negdot]; exact goal.up.flip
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

theorem right_break {r m b : Nat} {v : Vec} (hr : 6≤r) (s : Stair (K r) m v)
    (bk : K r<b) (lt : b<m) (sg : g m≤K r+1) (gb : g m≤b)
    (exc : v b-v (b+1)≤ -2) (goal : Root (dot m v) (v 1))
    (ones : ∀ i, b<i → i≤m → rho v m i=1) : False := by
  obtain ⟨h,_,gK,_,_⟩ := boundaries hr
  have ⟨_,k,_⟩ := sizes (by omega : 5≤r)
  obtain ⟨wt,ed,form⟩ := rest_data lt gb (by omega) ones
  have ml := mono (by omega : K r≤b+1)
  have mu := mono (by omega : b+1≤m)
  let a := min (K r) (g (b+1)-1)
  have ah : 13≤a ∧ a≤K r ∧ a<g (b+1) := by unfold a; omega
  let z := rest v m b
  have eq (i : Nat) (l : i≤a) : z i=v i := by
    unfold z
    rw [form i (by omega),span_off (by omega)]; simp
  have pa : Path a z := by
    refine ⟨?_,?_,?_⟩
    · rw [eq 1 (by omega)]; exact s.path.bias
    · rw [eq 2 (by omega),eq 3 (by omega),s.path.fixed]
    · intro i lo hi
      rw [eq _ (by omega),eq _ (by omega)]
      exact s.path.step i lo (by omega)
  have drop (i : Nat) (hi : i<b) : z i-z (i+1)≤v i-v (i+1) := by
    unfold z
    rw [form i (by omega),form (i+1) (by omega)]
    have := span_mono (k:=b) (m:=m) (i:=i)
    omega
  obtain ⟨neg,prev⟩ := s.prior b bk lt exc
  have p := s.middle b bk lt
  have end_ : z b=0 := by unfold z; omega
  have nonpos (i : Nat) (lo : K r≤i) (hi : i≤b) : z i≤0 := by
    have e := chain (z:=z) hi (fun j lo' hi' => by
      have := prev j (by omega) hi'
      have := drop j hi'
      omega)
    omega
  have first : z (K r)<0 := by
    have := nonpos (K r+1) (by omega) (by omega)
    have := drop (K r) bk
    omega
  have g0 := mono (show b≤b+1 by omega)
  refine right_impossible (by omega : 19≤K r) (by omega : K r≤b) ah.1 pa
    (by unfold a; omega) ?_ first nonpos (by rw [eq 1 (by omega)]; unfold z; rwa [wt])
  intro i lo hi
  have := drop i hi
  have := s.up i lo (by omega)
  omega

theorem Stair.shrink {r m : Nat} {v : Vec} (hr : 6≤r) (s : Stair (K r) m v)
    (sg : g m≤K r+1) (km : K r≤m) (goal : Root (dot m v) (v 1)) :
    ∃ y, Stair (H r) (K r) y ∧ y (K r)≤0 ∧ Root (dot (K r) y) (y 1) := by
  obtain ⟨h,_,_,_,_⟩ := boundaries hr
  have ⟨_,k,_⟩ := sizes (by omega : 5≤r)
  induction km with
  | refl => exact False.elim (anchor_path _ _ (by omega) s.path goal.up)
  | @step m km ih =>
    change K r≤m at km
    change Stair (K r) (m+1) v at s
    change g (m+1)≤K r+1 at sg
    by_cases e : v (m+1)=0
    · have mg := mono (show m≤m+1 by omega)
      have p : Root (dot m v) (v 1) := by
        change Root (dot (m+1) v) (v 1) at goal
        rwa [dot_step,e,Int.zero_mul,Int.add_zero] at goal
      exact ih (s.short (by omega)) (by omega) p
    by_cases ne : v (m+1)<0
    · exact False.elim (s.down (by omega) (by omega) goal sg ne)
    obtain ⟨b,bk,lt,gb,exc,ones⟩ := s.interrupt (by omega) (by omega) goal (by omega) (by omega)
    by_cases z : b=K r
    · subst b
      have t := rest_data lt gb (by omega) ones
      exact ⟨_,s.jump hr lt gb ones,by have := t.2.1; omega,by
        rw [t.1,t.2.2 1 (by omega),span_start hr (Nat.le_refl _) (by omega : 1≤H r)]
        simpa using goal⟩
    exact False.elim (right_break hr s (by omega : K r<b) lt sg gb exc goal ones)

#print axioms right_impossible
#print axioms right_break
#print axioms Stair.shrink
end CGGap
