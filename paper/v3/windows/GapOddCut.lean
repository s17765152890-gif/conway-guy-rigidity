import GapNearest
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy DigitTransfer

/-- Every interrupted path factors through a reflected triangular prefix,
without any parity or bias hypothesis. -/
theorem interrupted {m k l : Nat} {v : Vec} {s δ : Int} (hv : Free m v)
    (hm : m=T (k+1)+2+l) (hk : 5≤k) (hu : l≤k+1)
    (ramp : Ramp v m (T k+l)) (hs : s=1 ∨ s= -1)
    (bias : v 1=δ) (weight : dot m v= -50*s)
    (bad : ∃ i, 14≤i ∧ i≤m ∧ rho v m i≤0) :
    ∃ p, 4≤p ∧ p+2+l≤k ∧ Mirror p s δ := by
  have last : 0<v m := by rw [ramp.1]; decide
  have goal : dot m v=50 ∨ dot m v= -50 := by omega
  have a := tri_step k
  have gm : g m=T k+l+1 := by rw [hm,g_block k l hu]
  obtain ⟨i,lo,hi,neg⟩ := bad
  obtain ⟨b,lb,ub,bad,pos⟩ := last_bad (rho v m) hi neg
  have bg : b<g m := by
    by_cases e : g m≤b
    · have := free_pos v hv last (by omega) ub e; omega
    · omega
  obtain ⟨p,hp,eq,ne,wt,same⟩ := cut_shape hv (by omega : 15≤b+1) bg bad pos goal
  have e : b=T (p+1) := by omega
  subst b
  have pp := tri_lower (by omega : 2≤p)
  have ap := tri_step p
  have mir : Mirror p s δ := by
    have r := (inverse_encode pp (hv.restrict (by omega))).reflect pp
    rw [ne,Int.neg_one_mul] at r
    unfold Mirror E
    apply Z.change r <;> omega
  have ones := cut_row hv hp bg ne pos same
  have edge : rho v m (T (p+1))=0 := by
    unfold rho
    rw [←same (T (p+1)) (by have := tri_step p; omega) ub,Int.sub_self]
  have notneg : ∀ j, T (p+1)≤j → j≤m → 0≤rho v m j := by
    intro j h1 h2
    by_cases z : j=T (p+1)
    · rw [z,edge]; omega
    · have := pos j (by omega) h2; omega
  have pb : p+1≤k := by
    by_cases le : p+1≤k
    · exact le
    have lower := tri_mono (by omega : k+1≤p+1)
    have eq' : T k+l=T (p+1) := by omega
    have big := tail_two ramp gm (by omega)
    rw [eq'] at big
    have one := ones (T (p+1)+1) (by omega) (by have := tri_step (p+1); omega)
    omega
  have run := ramp_run hk hu hm hv ramp
  have bd := run_length hv hp pb (by omega : min (l+1) (k+1)≤k+1)
    (by omega) notneg ones run
  exact ⟨p,hp,by omega,mir⟩

/-- A one at the start of the positive part propagates to later rows. -/
theorem first_bound {m k : Nat} {v : Vec} (hv : Free m v)
    (pos : ∀ i, 14≤i → i≤m → 0<rho v m i)
    (ten : 1≤rho v m 10) (eleven : rho v m 11≤1)
    (low : 4≤k) (hi : T k+2≤m) : rho v m (T k+1)≤1 := by
  induction low with
  | refl => exact eleven
  | @step b hb ih =>
    change 4≤b at hb
    change T (b+1)+2≤m at hi
    change rho v m (T (b+1)+1)≤1
    have a := tri_step b
    have cur := ih (by omega)
    have ct : 1≤rho v m (T b) := by
      by_cases e : b=4
      · subst b; exact ten
      have lb := tri_mono (by omega : 5≤b)
      change 15≤T b at lb
      exact pos _ (by omega) (by omega)
    have z := tri_mono (by omega : 5≤b+1)
    change 15≤T (b+1) at z
    have child := pos (T (b+1)+2) (by omega) hi
    have c1 := c_tri (by omega : 1≤b)
    have c2 : c (T b+1)=T (b+1)+2 := c_interior b 0 (by omega)
    have eq := inc2 v (by omega : T b≤T (b+1)) hi c1 c2
    have big := tri_lower (by omega : 2≤b)
    have step := (hv.step (T b) (by omega) (by omega)).2
    rw [eq] at step
    omega

/-- Pull a run from row k back to row 5. -/
theorem back_to_five {m k len : Nat} {v : Vec} (hv : Free m v)
    (pos : ∀ i, 14≤i → i≤m → 0<rho v m i)
    (hk : 5≤k) (hl : len≤k+1) (inrange : T k+len≤m)
    (run : TwoRun v m k len) :
    ∀ j, 1≤j → j+k≤len+5 → 2≤rho v m (15+j) := by
  induction hk generalizing len with
  | refl => intro j lo hi; exact run j lo (by omega)
  | @step k hk ih =>
    change 5≤k at hk
    change T (k+1)+len≤m at inrange
    intro j lo hi
    cases len with
    | zero => omega
    | succ len =>
      have a := tri_step k
      have t := tri_mono hk
      change 15≤T k at t
      have prev := pos (T k) (by omega) (by omega)
      have down := run_back hv (by omega : 2≤k) (by omega : len≤k+1)
        inrange (by omega) run
      exact ih (by omega) (by omega : T k+len≤m) down j lo (by omega)

#print axioms interrupted
#print axioms first_bound
#print axioms back_to_five
end CGGap
