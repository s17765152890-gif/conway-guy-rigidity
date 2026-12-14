import GapSpan
import GapAnchorCut
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

/-- The relaxed steps are linked: a later step of size -2 forces all preceding
steps in the affected row to be nonpositive, strictly negative at its start. -/
structure Stair (h m : Nat) (v : Vec) : Prop where
  path : Path h v
  up : ∀ i, 1≤i → i<m → v i-v (i+1)≤1
  low : ∀ i, h≤i → i<m → -3≤v i-v (i+1)
  middle : ∀ i, h<i → i<m → -2≤v i-v (i+1)
  prior : ∀ j, h<j → j<m → v j-v (j+1)≤ -2 →
    (v h-v (h+1)≤ -1 ∧ ∀ i, h≤i → i<j → v i-v (i+1)≤0)

theorem Stair.short {h m n : Nat} {v : Vec} (s : Stair h m v) (e : n≤m) :
    Stair h n v :=
  ⟨s.path,fun i a b => s.up i a (by omega),fun i a b => s.low i a (by omega),
   fun i a b => s.middle i a (by omega),fun j a b => s.prior j a (by omega)⟩

theorem Stair.down {h m : Nat} {v : Vec} (s : Stair h m v)
    (hm : 19≤m) (hh : 13≤h) (goal : Root (dot m v) (v 1))
    (sg : g m≤h+1) (last : v m<0) : False := by
  have b : Anchor (dot m (fun i => -v i)) (-v 1) := by rw [negdot]; exact goal.up.flip
  apply anchor_break s.path.neg hm hh b (by omega)
  · intro i lo hi
    have := (s.path.step i lo (by omega)).1
    omega
  · intro i gl up
    have gn : 1≤g m := by have := bounds (by omega : 2≤m); unfold g; omega
    apply tail_above (h:=0) (by omega) _ gl (by omega) up
    intro j jl ju
    have := s.up j jl ju
    omega

/-- At least one correction between h and m is nonpositive. -/
theorem Stair.interrupt {h m : Nat} {v : Vec} (s : Stair h m v)
    (hm : 19≤m) (hh : 13≤h) (goal : Root (dot m v) (v 1))
    (sg : g m≤h+2) (last : 0<v m) :
    ∃ b, h≤b ∧ b<m ∧ g m≤b ∧ v b-v (b+1)≤ -2 ∧
      ∀ j, b<j → j≤m → rho v m j=1 := by
  have gm : g m≤m := by unfold g; omega
  have gn : 1≤g m := by have := bounds (by omega : 2≤m); unfold g; omega
  have fail : ∃ i, g m≤i ∧ i≤m ∧ rho v m i≤0 := by
    apply Classical.byContradiction; intro no
    apply anchor_break s.path hm hh goal.up sg (fun i lo hi => s.up i lo (by omega))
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
    · have := (s.path.step b (by omega) e).1; omega
    omega
  have a := s.low b bh bl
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
    have t := s.middle j (by omega) (by omega)
    change rho v m (j+1)=1
    omega

theorem span_start {r b m i : Nat} (hr : 6≤r) (bk : K r≤b) (le : i≤H r) :
    span b m i=0 := by
  have ce := (boundaries hr).2.2.2.1
  have a : g (b+1)>H r := by
    by_cases endp : g (b+1)≤H r
    · have := max_iff.mpr endp; omega
    omega
  exact span_off (by omega)

theorem Stair.jump {r m : Nat} {v : Vec} (hr : 6≤r) (s : Stair (K r) m v)
    (lt : K r<m) (sg : g m≤K r)
    (ones : ∀ i, K r<i → i≤m → rho v m i=1) :
    Stair (H r) (K r) (rest v m (K r)) := by
  obtain ⟨h,k,l⟩ := sizes (by omega : 5≤r)
  obtain ⟨_,_,form⟩ := rest_data lt sg (by omega) ones
  have fix (i : Nat) (a : i≤H r) : rest v m (K r) i=v i := by
    rw [form i (by omega),span_start hr (Nat.le_refl _) a]; simp
  have diff (i : Nat) (lo : 1≤i) (hi : i<K r) :
      -1+(span (K r) m i:Int)-span (K r) m (i+1)≤rest v m (K r) i-rest v m (K r) (i+1) ∧
      rest v m (K r) i-rest v m (K r) (i+1)≤1+(span (K r) m i:Int)-span (K r) m (i+1) := by
    have ⟨a,b⟩ := s.path.step i lo hi
    rw [form _ (by omega),form (i+1) (by omega)]
    omega
  have ⟨a,b,c⟩ := span_first hr lt
  have first_eq : span (K r) m (H r+1)=min m (K r+2)-K r := by
    unfold span; rw [(boundaries hr).2.2.2.2]
  have aux (i : Nat) (lo : H r<i) (hi : i<K r) :
      -2≤rest v m (K r) i-rest v m (K r) (i+1) := by
    have := span_mid (m:=m) hr lo hi
    have := diff i (by omega) hi
    omega
  refine ⟨⟨?_,?_,?_⟩,?_,?_,aux,?_⟩
  · rw [fix _ (by omega)]; exact s.path.bias
  · rw [fix _ (by omega),fix _ (by omega),s.path.fixed]
  · intro i lo hi
    rw [fix _ (by omega),fix _ (by omega)]
    exact s.path.step i lo (by omega)
  · intro i lo hi
    have := diff i lo hi
    have := span_mono (k:=K r) (m:=m) (i:=i)
    omega
  · intro i lo hi
    by_cases e : i=H r
    · subst i
      have := diff (H r) (by omega) hi
      omega
    have := aux i (by omega) hi; omega
  · intro j lo hi drop
    have je := span_mid (m:=m) hr lo hi
    have jd := diff j (by omega) hi
    have hd := diff (H r) (by omega) (by omega)
    refine ⟨by omega,?_⟩
    intro i il iu
    by_cases e : i=H r
    · subst i; omega
    have := span_mid (m:=m) hr (by omega : H r<i) (by omega)
    have := diff i (by omega) (by omega)
    omega

#print axioms Stair.down
#print axioms Stair.interrupt
#print axioms Stair.jump
end CGGap
