import GapStairAll

namespace CGGap
open BohmanWindow ConwayGuy JungPersistence

theorem five_growth {j : Nat} (hj : 8≤j) :
    9*(cgU j:Int)≤5*cgU (j+1) := by
  have step := cgU_rec_add (by omega : 2≤j+1)
  rw [Nat.add_sub_cancel] at step
  have low : 5≤cgR (j+1) := (cgR_ge_iff (by omega) (by decide)).mpr
    (by change 8≤j+1; omega)
  have a := JungEntry.growth (j-4)
  have b := JungEntry.growth (j-3)
  have c := JungEntry.growth (j-2)
  have d := JungEntry.growth (j-1)
  rw [show j-4+1=j-3 by omega] at a
  rw [show j-3+1=j-2 by omega] at b
  rw [show j-2+1=j-1 by omega] at c
  rw [show j-1+1=j by omega] at d
  have := cgU_mono (by unfold cgP; omega : cgP (j+1)≤j-4)
  omega

theorem pool_bound {n : Nat} (hn : 8≤n) : 4*P n<5*(cgU n:Int) := by
  induction hn with
  | refl => decide
  | @step n h ih =>
    change 4*P (n+1)<5*(cgU (n+1):Int)
    rw [P]
    have := five_growth h
    omega

theorem bias_margin {m n : Nat} (hm : 3≤m) (he : Early.E m≤n) :
    0<GapRollback.target m ∧ retained n+GapRollback.target m<2*weight n := by
  have hk : 7≤JungEntry.K m := by
    have a := JungEntry.base m
    rw [index_k]; have z := tri_mono (show 6≤m+3 by omega)
    change 21≤T (m+3) at z
    unfold K; omega
  have z := cgU_mono hk
  have v : cgU 7=44 := by decide
  unfold Early.E at he
  have a := JungEntry.growth (JungEntry.K m)
  have b := JungEntry.growth (JungEntry.K m+1)
  have c := JungEntry.growth (JungEntry.K m+2)
  change 3*cgU (JungEntry.K m+1)≤2*cgU (JungEntry.K m+2) at b
  change 3*cgU (JungEntry.K m+2)≤2*cgU (JungEntry.K m+3) at c
  have d := cgU_mono he
  have h0 := mass_full (by omega : 3≤n)
  have f := pool_bound (by omega : 8≤n)
  unfold GapRollback.target weight retained
  omega

theorem bias_range {m n : Nat} {f : Sign} (hm : 3≤m) (he : Early.E m≤n)
    (h : GapRollback.Gap n (GapRollback.target m) f) :
    moment f unitWeight n= -1 ∨ moment f unitWeight n=0 ∨ moment f unitWeight n=1 := by
  obtain ⟨a,v⟩ := h
  rw [GapRollback.expand] at v
  obtain ⟨lo,hi⟩ := bias_margin hm he
  obtain ⟨q,_,_,w,_⟩ := digitize a
  obtain ⟨q',_,_,w',_⟩ := digitize (negate_adm a)
  rw [negate_moment] at w'
  have hn : 0≤weight n := Int.ofNat_nonneg _
  by_cases e : 2≤moment f unitWeight n
  · have := Int.mul_le_mul_of_nonneg_right e hn; omega
  by_cases x : moment f unitWeight n≤ -2
  · have := Int.mul_le_mul_of_nonneg_right x hn; omega
  omega

/-- No bias restriction or eligibility of a backwards pivot is assumed. -/
theorem gap_iff {m n : Nat} (hm : 3≤m) (he : Early.E m≤n) :
    (∃ f, GapRollback.Gap n (GapRollback.target m) f) ↔ N m≤n := by
  have hn : 3≤n := by unfold Early.E at he; omega
  constructor
  · rintro ⟨f,h⟩
    apply Classical.byContradiction; intro no
    have k : JungEntry.K m<n := by unfold Early.E at he; omega
    rcases bias_range hm he h with e|e|e
    · exact gap_nonpositive hm k (by omega) (Or.inr rfl) ⟨f,h,e⟩
    · exact gap_nonpositive hm k (by omega) (Or.inl rfl) ⟨f,h,e⟩
    · exact no ((gap_one_iff hm hn).mp ⟨f,h,e⟩)
  · intro late
    obtain ⟨f,h,_⟩ := (gap_one_iff hm hn).mpr late
    exact ⟨f,h⟩

def gap (m n : Nat) := JungEntry.y n m - (cgU n - JungEntry.delta m)

theorem gap_cast {m n : Nat} (hm : 3≤m) (he : Early.E m≤n) :
    (gap m n:Int)=GapRollback.target m := by
  have := GapRollback.gap_value he
  have := (bias_margin hm he).1
  unfold gap; omega

/-- The gap itself first belongs to the retained difference set at N. -/
theorem gap_inD_iff {m n : Nat} (hm : 3≤m) (he : Early.E m≤n) :
    FixedTotal.InD (core n n) (gap m n) ↔ N m≤n := by
  have val := gap_cast hm he
  constructor
  · rintro ⟨a,ha,b,hb,eq⟩
    obtain ⟨f,ad,w,_⟩ := Early.lift (Nat.le_refl n) (t:= -GapRollback.target m)
      ⟨b,hb,a,ha,by omega⟩
    exact (gap_iff hm he).mp ⟨f,ad,w⟩
  · intro up
    obtain ⟨f,hf⟩ := all_starts m (by omega)
    obtain ⟨u,hu⟩ := high hf up
    obtain ⟨a,ha,b,hb,e⟩ := JungPersistence.realize hu n (by omega)
    rw [hu.bias,Int.one_mul,hu.value] at e
    unfold GapRollback.target at val
    exact ⟨a,ha,b,hb,by omega⟩

theorem two_remaining {m n : Nat} (hm : 3≤m) (he : Early.E m≤n) :
    (sums (replacement m n)).Nodup ↔
    n<N m ∧ ¬FixedTotal.InD (core n n) (cgU n-JungEntry.delta m) ∧
      ¬FixedTotal.InD (core n n) (JungEntry.y n m) := by
  have hn : 3≤n := by unfold Early.E at he; omega
  have kn : JungEntry.K m≤n := by unfold Early.E at he; omega
  have h0 := cgU_mono (JungEntry.base m)
  have h1 := cgU_mono kn
  have six : cgU 6=24 := by decide
  have less := (bias_margin hm he).1
  have eq := GapRollback.gap_value he
  have lt : cgU n-JungEntry.delta m<JungEntry.y n m := by omega
  have total : cgU n-JungEntry.delta m+JungEntry.y n m=cgU n+(cgU n-2) := by
    unfold JungEntry.y JungEntry.delta; omega
  have test := FixedTotal.three_tests (Early.original n hn) total (Nat.ne_of_lt lt)
  rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt lt),Nat.zero_add] at test
  unfold replacement
  rw [test,show JungEntry.y n m-(cgU n-JungEntry.delta m)=gap m n from rfl,gap_inD_iff hm he]
  constructor
  · rintro ⟨a,b,c⟩; exact ⟨by omega,a,b⟩
  · rintro ⟨a,b,c⟩; exact ⟨b,c,by omega⟩

#print axioms five_growth
#print axioms pool_bound
#print axioms bias_margin
#print axioms bias_range
#print axioms gap_iff
#print axioms gap_inD_iff
#print axioms two_remaining
end CGGap
