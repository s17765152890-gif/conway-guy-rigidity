import GapSmallCertified
namespace CGGap
open BohmanWindow ConwayGuy JungPersistence

/-- A terminal coefficient z is forced into [-1,1] by the weight bound.
Append it at n, then append zero signed coefficients through k-1. -/
theorem terminal_test {n k : Nat} {w b z : Int} {f : Sign} (hn : 8≤n) (nk : n<k)
    (s : Early.Admissible n f) (small : 0≤w ∧ retained n+w<2*weight n)
    (val : moment f weight n+z*weight n=w) (sum : moment f unitWeight n+z=b) :
    canSign k w b=true := by
  obtain ⟨q,t,rep,wt,ct⟩ := digitize s
  obtain ⟨q',_,_,wt',_⟩ := digitize (negate_adm s)
  rw [negate_moment] at wt'
  have pos : 0≤weight n := Int.ofNat_nonneg _
  have cap : -1≤z ∧ z≤1 := by
    by_cases a : 2≤z
    · have := Int.mul_le_mul_of_nonneg_right a pos; omega
    by_cases a : z≤ -2
    · have := Int.mul_le_mul_of_nonneg_right a pos; omega
    omega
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

theorem first_two_test {m : Nat} (hm : m=1 ∨ m=2) :
    canSign (N m) (weight (JungEntry.K m)-24) 1=false ∧
    canSign (N m) (weight (JungEntry.K m)-26) (-1)=false ∧
    canSign (N m) (2*weight (JungEntry.K m)-50) 0=false := by
  rcases hm with rfl|rfl
  · exact ⟨core1_x,core1_y,core1_g⟩
  · exact ⟨core2_x,core2_y,core2_g⟩

theorem small_inputs {m n : Nat} (hm : m=1 ∨ m=2) (he : Early.E m≤n) (up : n<N m) :
    ¬FixedTotal.InD (core n n) (cgU n-JungEntry.delta m) ∧
    ¬FixedTotal.InD (core n n) (JungEntry.y n m) ∧ ¬FixedTotal.InD (core n n) (gap m n) := by
  have floor : 10≤JungEntry.K m := by rcases hm with rfl|rfl <;> decide
  have big := cgU_mono floor
  have u : cgU 10=309 := by decide
  have g0 := GapRollback.gap_value he
  unfold Early.E at he
  have hn : 8≤n := by omega
  have a := JungEntry.growth (JungEntry.K m)
  have b := JungEntry.growth (JungEntry.K m+1)
  have c := JungEntry.growth (JungEntry.K m+2)
  change 3*cgU (JungEntry.K m+1)≤2*cgU (JungEntry.K m+2) at b
  change 3*cgU (JungEntry.K m+2)≤2*cgU (JungEntry.K m+3) at c
  have d := cgU_mono he
  have h0 := mass_full (by omega : 3≤n)
  have f0 := pool_bound hn
  have bounds (v : Int) (lo : 0≤v) (hi : v≤2*weight (JungEntry.K m)) :
      0≤v ∧ retained n+v<2*weight n := by
    unfold weight at hi ⊢; unfold retained; omega
  obtain ⟨tx,ty,tg⟩ := first_two_test hm
  have liftD (d : Nat) (bad : FixedTotal.InD (core n n) d) :
      ∃ f, Early.Admissible n f ∧ moment f unitWeight n*weight n-moment f weight n=(d:Int) := by
    obtain ⟨a,ha,b,hb,e⟩ := bad
    obtain ⟨f,adm,val,_⟩ := Early.lift (Nat.le_refl n) (t:=(d:Int)) ⟨a,ha,b,hb,by omega⟩
    rw [GapRollback.expand] at val
    exact ⟨f,adm,val⟩
  have le := cgU_mono (show JungEntry.K m≤n by omega)
  refine ⟨?_,?_,?_⟩
  · intro bad
    obtain ⟨f,adm,val⟩ := liftD _ bad
    refine Bool.noConfusion (tx.symm.trans (terminal_test (z:=1-moment f unitWeight n)
      hn up adm (bounds _ (by unfold weight; omega) (by unfold weight; omega)) ?_ (by omega)))
    rw [Int.sub_mul,Int.one_mul]
    rw [JungEntry.delta] at val
    unfold weight at val ⊢; omega
  · intro bad
    obtain ⟨f,adm,val⟩ := liftD _ bad
    refine Bool.noConfusion (ty.symm.trans (terminal_test (z:=moment f unitWeight n-1)
      hn up (negate_adm adm) (bounds _ (by unfold weight; omega) (by unfold weight; omega)) ?_
      (by rw [negate_moment]; omega)))
    rw [negate_moment,Int.sub_mul,Int.one_mul]
    rw [JungEntry.y,JungEntry.delta] at val
    unfold weight at val ⊢; omega
  · intro bad
    obtain ⟨f,adm,val⟩ := liftD _ bad
    refine Bool.noConfusion (tg.symm.trans (terminal_test (z:=moment f unitWeight n)
      hn up (negate_adm adm) (bounds _ (by unfold weight; omega) (by unfold weight; omega)) ?_
      (by rw [negate_moment]; omega)))
    rw [negate_moment]
    unfold GapRollback.target weight at g0
    unfold gap at val
    unfold weight at val ⊢; omega

#print axioms terminal_test
#print axioms first_two_test
#print axioms small_inputs
end CGGap
