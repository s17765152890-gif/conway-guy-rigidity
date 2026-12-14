import GapIsolate
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy DigitTransfer JungPersistence

theorem gap_value_full {m n : Nat} (hm : 1≤m) (kn : JungEntry.K m≤n) :
    (JungEntry.y n m : Int)-((cgU n-JungEntry.delta m:Nat):Int)=GapRollback.target m ∧
    0<GapRollback.target m := by
  have k := entry_floor hm
  have x := cgU_mono k
  have y := cgU_mono kn
  have a : cgU 10=309 := by decide
  unfold JungEntry.y JungEntry.delta GapRollback.target weight; omega

theorem GapAt.late {m n : Nat} {b : Int} (hit : GapAt m n b) (hm : 1≤m)
    (kn : JungEntry.K m≤n) : N m≤n := by
  obtain ⟨f,⟨adm,val⟩,_⟩ := hit
  obtain ⟨a,ha,b,hb,eq⟩ := realize_sign adm n (Nat.le_refl _)
  rw [GapRollback.expand] at val
  have y := gap_value_full hm kn
  exact (only_gap hm kn).2.2.2.mp ⟨b,hb,a,ha,by omega⟩

theorem bias_margin_full {m n : Nat} (hm : 1≤m) (he : Early.E m≤n) :
    0<GapRollback.target m ∧ retained n+GapRollback.target m<2*weight n := by
  have hk : 7≤JungEntry.K m := Nat.le_trans (by decide) (entry_floor hm)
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

theorem bias_range_full {m n : Nat} {f : Sign} (hm : 1≤m) (he : Early.E m≤n)
    (h : GapRollback.Gap n (GapRollback.target m) f) :
    moment f unitWeight n= -1 ∨ moment f unitWeight n=0 ∨ moment f unitWeight n=1 := by
  obtain ⟨a,v⟩ := h
  rw [GapRollback.expand] at v
  obtain ⟨lo,hi⟩ := bias_margin_full hm he
  obtain ⟨q,_,_,w,_⟩ := digitize a
  obtain ⟨q',_,_,w',_⟩ := digitize (negate_adm a)
  rw [negate_moment] at w'
  have hn : 0≤weight n := Int.ofNat_nonneg _
  by_cases e : 2≤moment f unitWeight n
  · have := Int.mul_le_mul_of_nonneg_right e hn; omega
  by_cases x : moment f unitWeight n≤ -2
  · have := Int.mul_le_mul_of_nonneg_right x hn; omega
  omega

theorem gap_plus {m n : Nat} (hm : 1≤m) (kn : JungEntry.K m≤n) :
    GapAt m n 1 ↔ N m≤n := by
  constructor
  · exact fun h => h.late hm kn
  · intro le
    obtain ⟨f,hf⟩ := all_starts m hm
    obtain ⟨u,hu⟩ := high hf le
    refine ⟨u,⟨⟨hu.range,hu.omit0,hu.omit2⟩,?_⟩,hu.bias⟩
    rw [GapRollback.expand,hu.bias,Int.one_mul,GapRollback.target]
    have := hu.value
    omega

/-- For zero bias the final coefficient can simply be removed.
Conversely a bias-one hit can be closed by a final minus sign. -/
theorem gap_balance {m n : Nat} (hm : 1≤m) (kn : JungEntry.K m≤n) :
    GapAt m n 0 ↔ N m+1≤n := by
  have k := entry_floor hm
  have floor := entry_before hm
  unfold Early.E at floor
  cases n with
  | zero => omega
  | succ n =>
    constructor
    · intro hit
      have late := hit.late hm kn
      obtain ⟨f,⟨adm,val⟩,bias⟩ := hit
      have prev : GapAt m n (-f n) := by
        have c : moment f unitWeight n= -f n := by
          rw [moment,unitWeight,Int.mul_one] at bias; omega
        refine ⟨f,⟨⟨fun i hi => adm.1 i (by omega),adm.2⟩,?_⟩,c⟩
        rw [GapRollback.expand,bias,Int.zero_mul,moment] at val
        rw [GapRollback.expand,c,Int.neg_mul]
        omega
      have := prev.late hm (by omega)
      omega
    · intro late
      obtain ⟨f,⟨adm,val⟩,bias⟩ := (gap_plus hm (by omega : JungEntry.K m≤n)).mpr (by omega)
      let u : Sign := fun i => if i=n then -1 else f i
      have same (i : Nat) (h : i<n) : u i=f i := if_neg (by omega)
      have last : u n= -1 := if_pos rfl
      have c : moment u unitWeight (n+1)=0 := by
        rw [moment,moment_same same,bias,last,unitWeight]; decide
      refine ⟨u,⟨⟨?_,by rw [same 0 (by omega),adm.2.1],by rw [same 2 (by omega),adm.2.2]⟩,?_⟩,c⟩
      · intro i hi
        by_cases e : i=n
        · rw [e,last]; decide
        rw [same _ (by omega)]; exact adm.1 _ (by omega)
      · rw [GapRollback.expand,bias,Int.one_mul] at val
        rw [GapRollback.expand,c,Int.zero_mul,moment,moment_same same,last,Int.neg_one_mul]
        omega

#print axioms gap_value_full
#print axioms GapAt.late
#print axioms bias_margin_full
#print axioms bias_range_full
#print axioms gap_plus
#print axioms gap_balance
end CGGap
