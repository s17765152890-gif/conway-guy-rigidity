import GapResult
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy JungPersistence

/-- Virtual coefficients at n and K. If n=K both terms affect the same
endpoint, and no exceptional interior step is needed. -/
theorem virtual_path {k n : Nat} {f : Sign} {z a : Int} (low : 8≤k)
    (kn : k≤n) (a0 : 0≤a) (a2 : a≤2) (adm : Early.Admissible n f)
    (target : Root (moment f weight n+z*weight n-a*weight k)
      (moment f unitWeight n+z-a)) :
    ∃ v, Stair k n v ∧ Root (dot n v) (v 1) := by
  obtain ⟨q,t,rep,wt,ct⟩ := digitize adm
  obtain ⟨v,start,pin,st,_,dt⟩ := encode rep n (by omega)
  let y := raise (raise v n z) k (-a)
  have form (i : Nat) (le : i≤n) : y i=v i+z-(if i≤k then a else 0) := by
    by_cases x : i≤k <;> simp [y,raise,le,x] <;> omega
  have first : y 1=moment f unitWeight n+z-a := by
    rw [form 1 (by omega),if_pos (by omega : 1≤k)]; omega
  have diff (i : Nat) (hi : i<n) :
      y i-y (i+1)=v i-v (i+1)-(if i=k then a else 0) := by
    rw [form i (by omega),form (i+1) hi]
    by_cases e : i=k
    · subst i; simp [show ¬k+1≤k by omega]; omega
    by_cases e' : i<k
    · rw [if_pos (by omega : i≤k),if_pos (by omega : i+1≤k),if_neg e]; omega
    rw [if_neg (by omega : ¬i≤k),if_neg (by omega : ¬i+1≤k),if_neg e]; omega
  have path : Path k y := by
    refine ⟨?_,?_,?_⟩
    · unfold Root at target
      by_cases e : y 1=0
      · exact ⟨by omega,by omega,0,by omega⟩
      exact ⟨by omega,by omega,-1,by omega⟩
    · rw [form 2 (by omega),form 3 (by omega),pin,if_pos (by omega : 2≤k),
        if_pos (by omega : 3≤k)]
    · intro i lo hi
      rw [diff i (by omega),if_neg (by omega : i≠k),Int.sub_zero]
      exact st i lo (by omega)
  have reg (i : Nat) (lo : k<i) (hi : i<n) : -1≤y i-y (i+1) := by
    rw [diff i hi,if_neg (by omega : i≠k),Int.sub_zero]; exact (st i (by omega) hi).1
  refine ⟨y,⟨path,?_,?_,?_,?_⟩,?_⟩
  · intro i lo hi; have := (st i lo hi).2; rw [diff _ hi]; split <;> omega
  · intro i lo hi; have := (st i (by omega) hi).1; rw [diff _ hi]; split <;> omega
  · intro i lo hi; have := reg i lo hi; omega
  · intro j lo hi ex; have := reg j lo hi; omega
  · rw [first]
    suffices e : dot n y=moment f weight n+z*weight n-a*weight k by rwa [e]
    unfold y
    rw [raise_dot _ kn,raise_dot v (Nat.le_refl n),dt,Int.neg_mul]
    unfold retained at wt; unfold weight at wt ⊢
    omega

def Hit (k n : Nat) : Prop :=
  ∃ f : Sign, Early.Admissible n f ∧ ∃ z a : Int, 0≤a ∧ a≤2 ∧
    Root (moment f weight n+z*weight n-a*weight k) (moment f unitWeight n+z-a)

/-- All three terms in the difference-set criterion yield one of the
same three small signed targets, at every n >= K. -/
theorem collision_hit {m n : Nat} (hm : 1≤m) (kn : JungEntry.K m≤n)
    (bad : ¬(sums (replacement m n)).Nodup) : Hit (JungEntry.K m) n := by
  have low := entry_floor hm
  have lower := cgU_mono low
  have ku := cgU_mono kn
  have h10 : cgU 10=309 := by decide
  have lt : cgU n-JungEntry.delta m<JungEntry.y n m := by
    unfold JungEntry.y JungEntry.delta; omega
  have total : cgU n-JungEntry.delta m+JungEntry.y n m=cgU n+(cgU n-2) := by
    unfold JungEntry.y JungEntry.delta; omega
  have test := FixedTotal.three_tests (Early.original n (by omega)) total (Nat.ne_of_lt lt)
  rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt lt),Nat.zero_add] at test
  have liftD (d : Nat) (hit : FixedTotal.InD (core n n) d) :
      ∃ f, Early.Admissible n f ∧ moment f unitWeight n*weight n-moment f weight n=(d:Int) := by
    obtain ⟨a,ha,b,hb,e⟩ := hit
    obtain ⟨f,adm,val,_⟩ := Early.lift (Nat.le_refl n) (t:=(d:Int)) ⟨a,ha,b,hb,by omega⟩
    rw [GapRollback.expand] at val
    exact ⟨f,adm,val⟩
  by_cases x : FixedTotal.InD (core n n) (cgU n-JungEntry.delta m)
  · obtain ⟨f,adm,val⟩ := liftD _ x
    refine ⟨f,adm,1-moment f unitWeight n,1,by decide,by decide,Or.inr (Or.inl ?_)⟩
    rw [Int.sub_mul,Int.one_mul,Int.one_mul]
    rw [JungEntry.delta] at val
    unfold weight at val ⊢; omega
  by_cases y : FixedTotal.InD (core n n) (JungEntry.y n m)
  · obtain ⟨f,adm,val⟩ := liftD _ y
    refine ⟨_,negate_adm adm,moment f unitWeight n-1,1,by decide,by decide,Or.inr (Or.inr ?_)⟩
    rw [negate_moment,negate_moment,Int.sub_mul,Int.one_mul,Int.one_mul]
    rw [JungEntry.y,JungEntry.delta] at val
    unfold weight at val ⊢; omega
  have g : FixedTotal.InD (core n n) (JungEntry.y n m-(cgU n-JungEntry.delta m)) := by
    apply Classical.byContradiction; intro h
    exact bad (test.mpr ⟨x,y,h⟩)
  obtain ⟨f,adm,val⟩ := liftD _ g
  refine ⟨_,negate_adm adm,moment f unitWeight n,2,by decide,by decide,Or.inl ?_⟩
  rw [negate_moment,negate_moment]
  unfold JungEntry.y JungEntry.delta at val
  unfold weight at val ⊢; omega

theorem no_hit_diagonal {k : Nat} (hk : 8≤k) : ¬Hit k k := by
  rintro ⟨_,adm,_,_,a,b,r⟩
  obtain ⟨v,s,z⟩ := virtual_path hk (Nat.le_refl _) a b adm r
  exact anchor_path _ _ hk s.path z.up

theorem no_hit_before {m n : Nat} (hm : 3≤m) (kn : JungEntry.K m≤n)
    (hi : n≤JungEntry.K (m+1)+2) : ¬Hit (JungEntry.K m) n := by
  intro h
  have low := entry_floor (show 1≤m by omega)
  rw [index_k] at low kn h
  rw [index_l] at hi
  obtain ⟨_,adm,_,_,a,b,r⟩ := h
  obtain ⟨v,s,z⟩ := virtual_path (by omega) kn a b adm r
  have t : g (L (m+3)+2)=K (m+3)+1 := g_block (m+3) 0 (by omega)
  have := mono hi
  exact stair_exclusion (show 6≤m+3 by omega) s (by omega) kn z

#print axioms virtual_path
#print axioms collision_hit
#print axioms no_hit_diagonal
#print axioms no_hit_before
end CGGap
