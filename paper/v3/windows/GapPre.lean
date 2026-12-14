import GapVirtual

namespace CGGap
open BohmanWindow ConwayGuy JungPersistence

theorem terminal_cap {n k : Nat} {w b z : Int} {f : Sign} (hn : 8≤n) (nk : n<k)
    (s : Early.Admissible n f) (cap : -1≤z ∧ z≤1)
    (val : moment f weight n+z*weight n=w) (sum : moment f unitWeight n+z=b) :
    canSign k w b=true := by
  obtain ⟨q,t,rep,wt,ct⟩ := digitize s
  have h : Z n (retained n+moment f weight n) ((DigitTransfer.slots n:Int)+moment f unitWeight n) :=
    ⟨q,t,rep,wt,ct⟩
  let d := (z+1).toNat
  have dx : (d:Int)=z+1 := by unfold d; omega
  have a := (h.add (by omega) d (by omega)).ones (by omega) nk
  rw [dx,Int.add_mul,Int.one_mul,P.eq_2 n] at a
  have p := mass_full (show 3≤n by omega)
  have r := mass_full (show 3≤k by omega)
  have y := CDescent.slot_count (show 3≤n by omega)
  have x := CDescent.slot_count (show 3≤k by omega)
  unfold canSign
  apply shortTest_complete
  unfold retained at a ⊢
  change moment f weight n+z*(cgU n:Int)=w at val
  apply a.change <;> omega

/-- Extra terminal value 2 at n=K+1 for the first two indices.
The test places the remaining signed digits on [0,n). -/
theorem extra_two {m : Nat} (hm : m=1 ∨ m=2) :
    let n := JungEntry.K m+1
    canSign n (2*weight (JungEntry.K m)-50-2*weight n) (-2)=false := by
  rcases hm with rfl|rfl <;> decide +kernel

theorem short_bridge {m n : Nat} {z : Int} {f : Sign} (hm : m=1 ∨ m=2)
    (kn : JungEntry.K m<n) (up : n<N m) (adm : Early.Admissible n f)
    (value : moment f weight n+z*weight n=2*weight (JungEntry.K m)-50)
    (count : moment f unitWeight n+z=0) : False := by
  have floor := entry_floor (show 1≤m by omega)
  have big := cgU_mono floor
  have ten : cgU 10=309 := by decide
  have h := pool_bound (show 8≤n by omega)
  have p := mass_full (show 3≤n by omega)
  have a := five_growth (show 8≤JungEntry.K m by omega)
  by_cases strict : retained n+(2*weight (JungEntry.K m)-50)<2*weight n
  · have pos : 0≤2*weight (JungEntry.K m)-50 := by unfold weight; omega
    have t := terminal_test (by omega) up adm ⟨pos,strict⟩ value count
    rw [(first_two_test hm).2.2] at t; contradiction
  have n1 : n=JungEntry.K m+1 := by
    by_cases e : n=JungEntry.K m+1
    · exact e
    have b := five_growth (show 8≤JungEntry.K m+1 by omega)
    have c := cgU_mono (show JungEntry.K m+1+1≤n by omega)
    unfold weight retained at strict; omega
  obtain ⟨q,t,rep,wt,ct⟩ := digitize adm
  obtain ⟨q',_,_,wt',_⟩ := digitize (negate_adm adm)
  rw [negate_moment] at wt'
  have nonneg : 0≤weight n := Int.ofNat_nonneg _
  have bound : retained n+(2*weight (JungEntry.K m)-50)<3*weight n ∧
      retained n<weight n+(2*weight (JungEntry.K m)-50) := by
    subst n; rcases hm with rfl|rfl <;> decide +kernel
  have two : z=2 := by
    by_cases e : z≥3
    · have := Int.mul_le_mul_of_nonneg_right e nonneg; omega
    by_cases e : z≤ -1
    · have a := Int.mul_le_mul_of_nonneg_right e nonneg
      rw [Int.neg_one_mul] at a
      omega
    by_cases e : z≤1
    · have t := terminal_cap (by omega) up adm ⟨by omega,e⟩ value count
      rw [(first_two_test hm).2.2] at t; contradiction
    omega
  subst z
  have ck : canSign n (2*weight (JungEntry.K m)-50-2*weight n) (-2)=true := by
    apply shortTest_complete
    exact ⟨q,t,rep,by omega,by omega⟩
  rw [n1,extra_two hm] at ck
  contradiction

theorem small_pre {m n : Nat} (hm : m=1 ∨ m=2) (kn : JungEntry.K m<n) (up : n<N m)
    (bad : ¬(sums (replacement m n)).Nodup) : False := by
  have floor := entry_floor (show 1≤m by omega)
  have big := cgU_mono floor
  have ten : cgU 10=309 := by decide
  have h := pool_bound (show 8≤n by omega)
  have p := mass_full (show 3≤n by omega)
  have a := five_growth (show 8≤JungEntry.K m by omega)
  have c := cgU_mono (by omega : JungEntry.K m+1≤n)
  have pos : 0≤weight (JungEntry.K m)-26 ∧
      retained n+weight (JungEntry.K m)<2*weight n := by
    unfold weight retained; omega
  have liftD (d : Nat) (hit : FixedTotal.InD (core n n) d) :
      ∃ f, Early.Admissible n f ∧ moment f unitWeight n*weight n-moment f weight n=(d:Int) := by
    obtain ⟨a,ha,b,hb,e⟩ := hit
    obtain ⟨f,adm,val,_⟩ := Early.lift (Nat.le_refl n) (t:=(d:Int)) ⟨a,ha,b,hb,by omega⟩
    rw [GapRollback.expand] at val
    exact ⟨f,adm,val⟩
  have ku := cgU_mono (show JungEntry.K m≤n by omega)
  have lt : cgU n-JungEntry.delta m<JungEntry.y n m := by
    unfold JungEntry.y JungEntry.delta; omega
  have total : cgU n-JungEntry.delta m+JungEntry.y n m=cgU n+(cgU n-2) := by
    unfold JungEntry.y JungEntry.delta; omega
  have test := FixedTotal.three_tests (Early.original n (by omega)) total (Nat.ne_of_lt lt)
  rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt lt),Nat.zero_add] at test
  obtain ⟨tx,ty,_⟩ := first_two_test hm
  apply bad
  apply test.mpr
  refine ⟨?_,?_,?_⟩
  · intro hit
    obtain ⟨f,adm,val⟩ := liftD _ hit
    refine Bool.noConfusion (tx.symm.trans (terminal_test (z:=1-moment f unitWeight n)
      (by omega) up adm ⟨by omega,by omega⟩ ?_ (by omega)))
    rw [Int.sub_mul,Int.one_mul]
    rw [JungEntry.delta] at val
    unfold weight at val ⊢; omega
  · intro hit
    obtain ⟨f,adm,val⟩ := liftD _ hit
    refine Bool.noConfusion (ty.symm.trans (terminal_test (z:=moment f unitWeight n-1)
      (by omega) up (negate_adm adm) ⟨by omega,by omega⟩ ?_ (by rw [negate_moment]; omega)))
    rw [negate_moment,Int.sub_mul,Int.one_mul]
    rw [JungEntry.y,JungEntry.delta] at val
    unfold weight at val ⊢; omega
  · intro hit
    obtain ⟨f,adm,val⟩ := liftD _ hit
    apply short_bridge (z:=moment f unitWeight n) hm kn up (negate_adm adm) _
      (by rw [negate_moment]; omega)
    rw [negate_moment]
    unfold JungEntry.y JungEntry.delta at val
    unfold weight at val ⊢; omega

#print axioms terminal_cap
#print axioms extra_two
#print axioms short_bridge
#print axioms small_pre
end CGGap
