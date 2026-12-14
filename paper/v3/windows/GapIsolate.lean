import GapEternal
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy JungPersistence

theorem single_forever {m n : Nat} {f : Sign} {z : Int} (hm : 1≤m)
    (kn : JungEntry.K m≤n) (adm : Early.Admissible n f)
    (target : Pair (moment f weight n+z*weight n-weight (JungEntry.K m))
      (moment f unitWeight n+z-1)) : False := by
  have lower := entry_floor hm
  obtain ⟨q,t,rep,wt,ct⟩ := digitize adm
  obtain ⟨v,a,pin,st,tail,dt⟩ := encode rep n (by omega)
  let y := raise (raise v n z) (JungEntry.K m) (-1)
  have form (i : Nat) (le : i≤n) : y i=v i+z-(if i≤JungEntry.K m then 1 else 0) := by
    by_cases x : i≤JungEntry.K m <;> simp [y,raise,le,x] <;> omega
  have first : y 1=moment f unitWeight n+z-1 := by
    rw [form 1 (by omega),if_pos (by omega : 1≤JungEntry.K m)]; omega
  have diff (i : Nat) (hi : i<n) :
      y i-y (i+1)=v i-v (i+1)-(if i=JungEntry.K m then 1 else 0) := by
    rw [form i (by omega),form (i+1) hi]
    split <;> split <;> split <;> omega

  apply side_impossible hm n y kn
  refine ⟨?_,?_,?_⟩
  · rw [form 2 (by omega),form 3 (by omega),pin,if_pos (by omega : 2≤JungEntry.K m),
        if_pos (by omega : 3≤JungEntry.K m)]
  · rw [first]
    suffices e : dot n y=moment f weight n+z*weight n-weight (JungEntry.K m) by rwa [e]
    unfold y
    rw [raise_dot _ kn,raise_dot v (Nat.le_refl n),dt,Int.neg_one_mul]
    unfold retained at wt
    unfold weight at wt ⊢
    omega
  · intro i l u
    rw [diff _ u,Int.sub_add_cancel]; exact st _ l u

/-- Both new entries avoid the entire difference set forever. -/
theorem no_single_all {m n : Nat} (hm : 1≤m) (kn : JungEntry.K m≤n) :
    ¬FixedTotal.InD (core n n) (cgU n-JungEntry.delta m) ∧
    ¬FixedTotal.InD (core n n) (JungEntry.y n m) := by
  have h := cgU_mono (JungEntry.base m)
  have h6 : cgU 6=24 := by decide
  have h' := cgU_mono kn
  have liftD (d : Nat) (bad : FixedTotal.InD (core n n) d) :
      ∃ f, Early.Admissible n f ∧ moment f unitWeight n*weight n-moment f weight n=(d:Int) := by
    obtain ⟨a,ha,b,hb,e⟩ := bad
    obtain ⟨f,adm,val,_⟩ := Early.lift (Nat.le_refl n) (t:=(d:Int)) ⟨a,ha,b,hb,by omega⟩
    rw [GapRollback.expand] at val
    exact ⟨f,adm,val⟩
  constructor
  · intro bad
    obtain ⟨f,adm,val⟩ := liftD _ bad
    apply single_forever (z:=1-moment f unitWeight n) hm kn adm
    left
    rw [Int.sub_mul,Int.one_mul]
    rw [JungEntry.delta] at val
    unfold weight at val ⊢; omega
  · intro bad
    obtain ⟨f,adm,val⟩ := liftD _ bad
    apply single_forever (z:=moment f unitWeight n-1) hm kn (negate_adm adm)
    right
    rw [negate_moment,negate_moment,Int.sub_mul,Int.one_mul]
    rw [JungEntry.y,JungEntry.delta] at val
    unfold weight at val ⊢; omega

theorem one_entry {C : List Nat} {x : Nat} (nd : (sums C).Nodup) (out : ¬FixedTotal.InD C x) :
    (sums (x::C)).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨nd,List.pairwise_map.mpr (nd.imp (by intro a b ne eq; apply ne; omega)),?_⟩
  intro a ha z hz eq
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
  exact out ⟨a,ha,b,hb,eq⟩

/-- This conclusion includes every n at and after the first collision
of the two-entry replacement. -/
theorem singles_always_distinct {m n : Nat} (hm : 1≤m) (kn : JungEntry.K m≤n) :
    (sums ((cgU n-JungEntry.delta m)::core n n)).Nodup ∧
    (sums (JungEntry.y n m::core n n)).Nodup := by
  have k := entry_floor hm
  have old := Early.original n (by omega)
  have nd : (sums (core n n)).Nodup :=
    (List.pairwise_append.mp (List.pairwise_append.mp old).1).1
  obtain ⟨x,y⟩ := no_single_all hm kn
  exact ⟨one_entry nd x,one_entry nd y⟩

/-- A collision necessarily exchanges the two new entries. -/
theorem only_gap {m n : Nat} (hm : 1≤m) (kn : JungEntry.K m≤n) :
    let x := cgU n-JungEntry.delta m
    let y := JungEntry.y n m
    let c := core n n
    ¬FixedTotal.InD c x ∧ ¬FixedTotal.InD c y ∧ ¬FixedTotal.InD c (x+y) ∧
    (FixedTotal.InD c (y-x) ↔ N m≤n) := by
  have low := entry_floor hm
  have h := cgU_mono low
  have u := cgU_mono kn
  have ten : cgU 10=309 := by decide
  have lt : cgU n-JungEntry.delta m<JungEntry.y n m := by
    unfold JungEntry.y JungEntry.delta; omega
  have total : cgU n-JungEntry.delta m+JungEntry.y n m=cgU n+(cgU n-2) := by
    unfold JungEntry.y JungEntry.delta; omega
  have old := Early.original n (by omega)
  have test := FixedTotal.three_tests old total (Nat.ne_of_lt lt)
  rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt lt),Nat.zero_add] at test
  obtain ⟨x,y⟩ := no_single_all hm kn
  refine ⟨x,y,FixedTotal.total_absent old total,?_⟩
  constructor
  · intro e
    apply (from_K hm kn).mp
    intro nd
    exact (test.mp nd).2.2 e
  · intro late
    apply Classical.byContradiction; intro no
    exact persistent_collision hm late (test.mpr ⟨x,y,no⟩)

#print axioms single_forever
#print axioms no_single_all
#print axioms one_entry
#print axioms singles_always_distinct
#print axioms only_gap
end CGGap
