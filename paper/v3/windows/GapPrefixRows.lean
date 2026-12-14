import GapPriorExample
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy JungPersistence

/-- The actual coefficient row is retained. In particular reverse_cut
can be iterated without choosing a new set of coefficients. -/
def HitRow (m n : Nat) (b : Int) (f : Sign) : Prop :=
  GapRollback.Gap n (GapRollback.target m) f ∧ moment f unitWeight n=b

theorem hitRow_iff {m n : Nat} {f : Sign} {b : Int} :
    HitRow m n b f ↔ Early.Admissible n f ∧ moment f unitWeight n=b ∧
      moment f weight n=b*weight n+GapRollback.target m := by
  unfold HitRow GapRollback.Gap
  rw [GapRollback.expand]
  constructor
  · rintro ⟨⟨a,v⟩,e⟩; rw [e] at v; exact ⟨a,e,by omega⟩
  · rintro ⟨a,e,v⟩; exact ⟨⟨a,by rw [e,v]; omega⟩,e⟩

def prefixPath (f : Sign) (i : Nat) : Int := -moment f unitWeight i

theorem prefix_eval (n : Nat) (f : Sign) :
    dot n (prefixPath f)=moment f weight n-moment f unitWeight n*weight n := by
  induction n with
  | zero => simp [dot,total,moment]
  | succ n ih =>
    rw [dot_step,ih,prefixPath,moment,moment,unitWeight,Int.mul_one,
      d,Nat.add_sub_cancel,Int.neg_mul,Int.mul_sub,Int.add_mul,Int.add_mul,Int.add_mul]
    unfold weight
    omega

theorem prefix_step (f : Sign) (i : Nat) :
    prefixPath f i-prefixPath f (i+1)=f i := by
  rw [prefixPath,prefixPath,moment,unitWeight,Int.mul_one]; omega

theorem hit_path {m n : Nat} {f : Sign} {b : Int} (hm : 1≤m) (kn : JungEntry.K m<n)
    (hit : HitRow m n b f) :
    let v := raise (prefixPath f) (JungEntry.K m) (-2)
    Exchange (JungEntry.K m) n v ∧ v n= -b := by
  have low := entry_floor hm
  obtain ⟨adm,c,v⟩ := hitRow_iff.mp hit
  let y := raise (prefixPath f) (JungEntry.K m) (-2)
  have form (i : Nat) : y i=prefixPath f i-(if i≤JungEntry.K m then 2 else 0) := by
    by_cases z : i≤JungEntry.K m <;> simp [y,raise,z] <;> omega
  change Exchange _ _ y ∧ y n= -b
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · rw [form,form,if_pos (by omega : 2≤JungEntry.K m),if_pos (by omega : 3≤JungEntry.K m)]
    have := prefix_step f 2; rw [adm.2.2] at this
    change prefixPath f 2-prefixPath f 3=0 at this
    omega
  · rw [form,if_pos (by omega : 1≤JungEntry.K m)]
    simp [prefixPath,moment,adm.2.1]
  · unfold y
    rw [raise_dot _ (by omega : JungEntry.K m≤n),prefix_eval,v,c,GapRollback.target]
    unfold weight; omega
  · intro i l u
    obtain ⟨lo,hi⟩ := adm.1 i u
    have e := prefix_step f i
    rw [form,form]
    unfold UnitStep; split <;> split <;> split <;> omega
  · rw [form,if_neg (by omega : ¬n≤JungEntry.K m),prefixPath,c]; omega

theorem reverse_row_cut {m n : Nat} {f : Sign} (hm : 1≤m) (kn : JungEntry.K m≤n)
    (hit : HitRow m n (-1) f) :
    ∃ k, m+5≤k ∧ T (k+2)<n ∧ HitRow m (T k) 1 f := by
  have late := GapAt.late (show GapAt m n (-1) from ⟨f,hit⟩) hm kn
  have lt := (late_indices hm late).2.1
  obtain ⟨ex,last⟩ := hit_path hm lt hit
  obtain ⟨k,high,small,neg,eq⟩ := ex.reverse_cut hm late (by omega)
  have le := tri_mono (show k≤k+2 by omega)
  have low : JungEntry.K m<T k := tri_strict (by omega : m+3<k)
  rw [ex.target,raise_dot _ (by omega : JungEntry.K m≤T k),prefix_eval] at eq
  have bias : moment f unitWeight (T k)=1 := by
    simp [raise,prefixPath,if_neg (by omega : ¬T k≤JungEntry.K m)] at neg
    omega
  rw [bias,Int.one_mul] at eq
  have a := hit.1.1
  refine ⟨k,high,small,hitRow_iff.mpr ⟨⟨fun i l => a.1 i (by omega),a.2⟩,bias,?_⟩⟩
  rw [Int.one_mul,GapRollback.target]
  unfold weight at *; omega

#print axioms hitRow_iff
#print axioms prefix_eval
#print axioms prefix_step
#print axioms hit_path
#print axioms reverse_row_cut
end CGGap
