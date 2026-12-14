import GapEdgeFront
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy DigitTransfer

/-- A run reaching the end of a row cannot follow a cut at any earlier row. -/
theorem full_no_cut {m k l : Nat} {v : Vec} (hv : Free m v)
    (hm : m=T (k+1)+2+l) (hk : 5≤k) (hl : k≤l) (hu : l≤k+1)
    (ramp : Ramp v m (T k+l)) (goal : dot m v=50 ∨ dot m v= -50) :
    ∀ i, 14≤i → i≤m → 0<rho v m i := by
  intro i lo hi
  have a := tri_step k
  have gm : g m=T k+l+1 := by rw [hm,g_block k l hu]
  have last := ramp.1
  apply Classical.byContradiction; intro fail
  obtain ⟨b,lb,ub,bad,pos⟩ := last_bad (rho v m) hi (by omega : rho v m i≤0)
  have bg : b<g m := by
    by_cases e : g m≤b
    · have := free_pos v hv (by omega) (by omega) ub e; omega
    · omega
  obtain ⟨p,hp,eq,ne,_,same⟩ := cut_shape hv (by omega : 15≤b+1) bg bad pos goal
  have e : b=T (p+1) := by omega
  subst b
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
  omega

/-- Full rows force all earlier full rows as long as their starting
triangular coefficients stay nonnegative. -/
theorem full_back {m k : Nat} {v : Vec} (hv : Free m v)
    (bound : T k+(k+1)≤m) (run : TwoRun v m k (k+1))
    (pos : ∀ b, 4≤b → b<k → 0≤rho v m (T b)) :
    ∀ b, 4≤b → b≤k → TwoRun v m b (b+1) := by
  induction k with
  | zero => intro b h u; omega
  | succ k ih =>
    intro b h u
    by_cases e : b=k+1
    · rw [e]; exact run
    have a := tri_step k
    have down := run_back hv (by omega : 2≤k) (by omega : k+1≤k+1)
      bound (pos k (by omega) (by omega)) run
    exact ih (by omega) down (fun j hj lj => pos j hj (by omega)) b h (by omega)

theorem lower_edge_excluded {k l : Nat} {s : Int} (hk : 5≤k) (hl : k≤l)
    (hu : l≤k+1) (hs : s=1 ∨ s= -1) (more : s= -1 ∨ 6≤k) :
    ¬Spectrum k l s (-6) := by
  rintro ⟨q,t,r,w,ct⟩
  let m := T (k+1)+2+l
  have a := tri_step k
  have low := tri_mono hk
  have five : T 5=15 := by decide
  have ident := block_identity (by omega : 2≤k) hu
  have hm : m=T (k+1)+2+l := rfl
  obtain ⟨v,hv,bias,dot,ramp⟩ := to_ramp (s:=s) (δ:= -6)
    (by omega : 3≤T k+l) (by omega : T k+l+2≤m) r (by rw [hm]; omega) (by omega)
  have goal : BohmanElim.dot m v=50 ∨ BohmanElim.dot m v= -50 := by omega
  have pos := full_no_cut hv hm hk hl hu ramp goal
  obtain ⟨ten,exclude⟩ := edge_front (by omega) hv bias goal pos
  have aux (b : Nat) (h : 4≤b) (u : b<k) : 0≤rho v m (T b) := by
    by_cases e : b=4
    · rw [e,show T 4=10 by decide]; omega
    have aa := tri_mono (show 5≤b by omega)
    have bb := tri_mono (show b≤k by omega)
    have := pos (T b) (by omega) (by omega)
    omega
  have run := ramp_run hk hu hm hv ramp
  rw [Nat.min_eq_right (by omega : k+1≤l+1)] at run
  have down := full_back hv (by omega : T k+(k+1)≤m) run aux
  have d4 := down 4 (by decide) (by omega)
  have d5 := down 5 (by decide) (by omega)
  have row (i : Nat) (lo : 11≤i) (hi : i≤21) : 2≤rho v m i := by
    by_cases mid : i≤15
    · have := d4 (i-10) (by omega) (by omega)
      rwa [show T 4+(i-10)=i by rw [show T 4=10 by decide]; omega] at this
    · have := d5 (i-15) (by omega) (by omega)
      rwa [show T 5+(i-15)=i by omega] at this
  apply exclude (fun i h u => row i h (by omega))
  rcases more with sign|six
  · left; omega
  right
  have d6 := down 6 (by decide) six
  have aa := tri_mono six
  change 21≤T k at aa
  have z22 : 2≤rho v m 22 := d6 1 (by decide) (by decide)
  have z23 : 2≤rho v m 23 := d6 2 (by decide) (by decide)
  have z15 := row 15 (by decide) (by decide)
  have z17 := row 17 (by decide) (by decide)
  have eq1 := inc2 v (by decide : 15≤21) (by omega : 21+2≤m)
    (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
  have eq2 := inc2 v (by decide : 10≤15) (by omega : 15+2≤m)
    (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
  have st1 := (hv.step 15 (by decide) (by omega)).2
  have st2 := (hv.step 10 (by decide) (by omega)).2
  rw [eq1] at st1
  rw [eq2] at st2
  simp only [Nat.reduceAdd] at st1 st2
  omega

#print axioms full_no_cut
#print axioms full_back
#print axioms lower_edge_excluded
end CGGap
