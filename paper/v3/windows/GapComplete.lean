import GapExtreme
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy JungPersistence

/-- Append the terminal coefficient z and subtract a single copy of u[K].
No bound or sign on z is required. -/
theorem single_reduction {r n : Nat} {f : Sign} {z : Int} (hr : 6≤r)
    (kn : K r<n) (bound : n≤L r+3) (adm : Early.Admissible n f)
    (target : Root (moment f weight n+z*weight n-weight (K r))
      (moment f unitWeight n+z-1)) : False := by
  obtain ⟨h,_,_,_,_⟩ := boundaries hr
  obtain ⟨_,k,l⟩ := sizes (by omega : 5≤r)
  obtain ⟨q,t,rep,wt,ct⟩ := digitize adm
  obtain ⟨v,a,pin,st,tail,dt⟩ := encode rep n (by omega)
  let y := raise (raise v n z) (K r) (-1)
  have form (i : Nat) (le : i≤n) : y i=v i+z-(if i≤K r then 1 else 0) := by
    by_cases x : i≤K r <;> simp [y,raise,le,x] <;> omega
  have first : y 1=moment f unitWeight n+z-1 := by
    rw [form 1 (by omega),if_pos (by omega : 1≤K r)]; omega
  have diff (i : Nat) (hi : i<n) :
      y i-y (i+1)=v i-v (i+1)-(if i=K r then 1 else 0) := by
    rw [form i (by omega),form (i+1) hi]
    split <;> split <;> split <;> omega
  have low : Path (K r) y := by
    refine ⟨?_,?_,?_⟩
    · unfold Root at target
      by_cases e : y 1=0
      · exact ⟨by omega,by omega,0,by omega⟩
      exact ⟨by omega,by omega,-1,by omega⟩
    · rw [form 2 (by omega),form 3 (by omega),pin,if_pos (by omega : 2≤K r),
        if_pos (by omega : 3≤K r)]
    · intro i lo hi
      rw [diff i (by omega),if_neg (by omega : i≠K r),Int.sub_zero]
      exact st i lo (by omega)
  have reg (i : Nat) (lo : K r<i) (hi : i<n) : -1≤y i-y (i+1) := by
    rw [diff i hi,if_neg (by omega : i≠K r),Int.sub_zero]; exact (st i (by omega) hi).1
  have stair : Stair (K r) n y := by
    refine ⟨low,?_,?_,?_,?_⟩
    · intro i lo hi; have := (st i lo hi).2; rw [diff _ hi]; split <;> omega
    · intro i lo hi; have := (st i (by omega) hi).1; rw [diff _ hi]; split <;> omega
    · intro i lo hi; have := reg i lo hi; omega
    · intro j lo hi ex; have := reg j lo hi; omega
  apply singles_path hr stair kn bound reg
  · have := (st (K r) (by omega) kn).1
    rw [diff _ kn,if_pos rfl]; omega
  · rw [first]
    suffices e : dot n y=moment f weight n+z*weight n-weight (K r) by rwa [e]
    unfold y
    rw [raise_dot _ (by omega : K r≤n),raise_dot v (Nat.le_refl n),dt,Int.neg_one_mul]
    unfold retained at wt
    unfold weight at wt ⊢
    omega

theorem no_single {m n : Nat} (hm : 3≤m) (he : Early.E m≤n) (up : n<N m) :
    ¬FixedTotal.InD (core n n) (cgU n-JungEntry.delta m) ∧
    ¬FixedTotal.InD (core n n) (JungEntry.y n m) := by
  have h := cgU_mono (JungEntry.base m)
  have h6 : cgU 6=24 := by decide
  unfold Early.E at he
  have h' := cgU_mono (show JungEntry.K m≤n by omega)
  rw [index_k] at he h h'
  rw [index_n hm] at up
  have liftD (d : Nat) (bad : FixedTotal.InD (core n n) d) :
      ∃ f, Early.Admissible n f ∧ moment f unitWeight n*weight n-moment f weight n=(d:Int) := by
    obtain ⟨a,ha,b,hb,e⟩ := bad
    obtain ⟨f,adm,val,_⟩ := Early.lift (Nat.le_refl n) (t:=(d:Int)) ⟨a,ha,b,hb,by omega⟩
    rw [GapRollback.expand] at val
    exact ⟨f,adm,val⟩
  constructor
  · intro bad
    obtain ⟨f,adm,val⟩ := liftD _ bad
    apply single_reduction (z:=1-moment f unitWeight n) (show 6≤m+3 by omega)
      (by omega) (by omega) adm
    right; left
    rw [Int.sub_mul,Int.one_mul]
    rw [JungEntry.delta,index_k] at val
    unfold weight at val ⊢; omega
  · intro bad
    obtain ⟨f,adm,val⟩ := liftD _ bad
    apply single_reduction (z:=moment f unitWeight n-1) (show 6≤m+3 by omega)
      (by omega) (by omega) (negate_adm adm)
    right; right
    rw [negate_moment,negate_moment,Int.sub_mul,Int.one_mul]
    rw [JungEntry.y,JungEntry.delta,index_k] at val
    unfold weight at val ⊢; omega

/-- Sharp first collision after entry for Jung's offsets m≥3. -/
theorem first_collision {m n : Nat} (hm : 3≤m) (he : Early.E m≤n) :
    ¬(sums (replacement m n)).Nodup ↔ N m≤n := by
  constructor
  · intro bad
    apply Classical.byContradiction; intro no
    have up : n<N m := by omega
    exact bad ((two_remaining hm he).mpr ⟨up,no_single hm he up⟩)
  · exact persistent_collision (by omega)

/-- The full height-and-distinctness window in the original project notation. -/
theorem valid_iff {m n : Nat} (hm : 3≤m) (hn : 3≤n) :
    JungEntry.y n m < JungEntry.benchmark n ∧ (sums (replacement m n)).Nodup ↔
      JungEntry.K m+3≤n ∧ n<JungEntry.K (m+1)+4 := by
  rw [JungEntry.entry_iff (by omega : 1≤m) hn]
  have e : N m=JungEntry.K (m+1)+4 := by rw [index_n hm,index_l]
  constructor
  · rintro ⟨lo,d⟩
    have u : ¬N m≤n := fun x => (first_collision hm lo).mpr x d
    exact ⟨lo,by omega⟩
  · rintro ⟨lo,hi⟩
    have up : n<N m := by omega
    exact ⟨lo,(two_remaining hm lo).mpr ⟨up,no_single hm lo up⟩⟩

#print axioms single_reduction
#print axioms no_single
#print axioms first_collision
#print axioms valid_iff
end CGGap
