import GapBiasLaw
namespace CGGap
open ConwayGuy JungPersistence Early

/-- Actual subsets in the list's original order. Shared entries may occur
on both sides and cancel in both differences. -/
def TwoSubsets (C : List Nat) (t b : Int) : Prop :=
  ∃ A B : List Nat, A.Sublist C ∧ B.Sublist C ∧
    (A.sum:Int)-B.sum=t ∧ (A.length:Int)-B.length=b

theorem subsets_cons (x : Nat) (C : List Nat) (t b : Int) :
    TwoSubsets (x::C) t b ↔
    TwoSubsets C t b ∨ TwoSubsets C (t-x) (b-1) ∨ TwoSubsets C (t+x) (b+1) := by
  constructor
  · rintro ⟨A,B,ha,hd,rfl,rfl⟩
    rcases List.sublist_cons_iff.mp ha with a|⟨A,rfl,a⟩ <;>
      rcases List.sublist_cons_iff.mp hd with d|⟨B,rfl,d⟩
    · exact Or.inl ⟨A,B,a,d,rfl,rfl⟩
    · right; right; exact ⟨A,B,a,d,by simp <;> omega,by simp <;> omega⟩
    · right; left; exact ⟨A,B,a,d,by simp <;> omega,by simp <;> omega⟩
    · left; exact ⟨A,B,a,d,by simp <;> omega,by simp <;> omega⟩
  · rintro (⟨A,B,a,d,e,f⟩|⟨A,B,a,d,e,f⟩|⟨A,B,a,d,e,f⟩)
    · exact ⟨A,B,a.cons x,d.cons x,e,f⟩
    · exact ⟨x::A,B,a.cons₂ x,d.cons x,by simp <;> omega,by simp <;> omega⟩
    · exact ⟨A,x::B,a.cons x,d.cons₂ x,by simp <;> omega,by simp <;> omega⟩

theorem counted_lift {n j : Nat} (hj : j≤n) {t b : Int} (d : TwoSubsets (core n j) t b) :
    ∃ f, Admissible n f ∧ val n f j=t ∧ moment f unitWeight j=b ∧ ∀ i, j≤i → f i=0 := by
  induction j generalizing t b with
  | zero =>
    simp [TwoSubsets,core] at d
    exact ⟨fun _ => 0,⟨by intro i hi; simp,rfl,rfl⟩,by simp [val]; omega,
      by simp [moment]; omega,by simp⟩
  | succ j ih =>
    rw [core] at d
    split at d
    · obtain ⟨f,h,v,c,z⟩ := ih (by omega) d
      exact ⟨f,h,by simp [val,z j (by omega),v],by simp [moment,z j (by omega),c],
        fun i e => z i (by omega)⟩
    next ne =>
      have le := cgU_mono (show j≤n by omega)
      have ex : ∃ a : Int, -1≤a ∧ a≤1 ∧ TwoSubsets (core n j) (t-a*Early.R n j) (b-a) := by
        rcases (subsets_cons _ _ _ _).mp d with h|h|h
        · exact ⟨0,by decide,by decide,by simpa using h⟩
        · refine ⟨1,by decide,by decide,?_⟩
          rw [show t-1*Early.R n j=t-↑(cgU n-cgU j) by unfold Early.R; simp; omega]
          exact h
        · refine ⟨-1,by decide,by decide,?_⟩
          rw [show t-(-1)*Early.R n j=t+↑(cgU n-cgU j) by unfold Early.R; simp; omega]; simpa using h
      obtain ⟨a,l,r,e⟩ := ex
      obtain ⟨f,⟨sm,z0,z2⟩,v,c,z⟩ := ih (by omega) e
      refine ⟨changeAt f j a,⟨?_,?_,?_⟩,?_,?_,?_⟩
      · intro i hi
        by_cases h : i=j
        · subst i; simp [changeAt,z j (by omega)]; omega
        · simpa [changeAt,h] using sm i hi
      · simp [changeAt,show 0≠j by omega,z0]
      · simp [changeAt,show 2≠j by omega,z2]
      · rw [update,val,z j (by omega),v]; simp
      · have same (i : Nat) (lo : i<j) : changeAt f j a i=f i := if_neg (by omega)
        rw [moment,moment_same same,c]
        simp [changeAt,z _ (Nat.le_refl _),unitWeight]
      · intro i hi; simp [changeAt,show i≠j by omega,z i (by omega)]

theorem counted_realize {n : Nat} {f : Sign} (hf : Admissible n f)
    (k : Nat) (hk : k≤n) :
    TwoSubsets (core n k) (val n f k) (moment f unitWeight k) := by
  induction k with
  | zero => exact ⟨[],[],List.nil_sublist _,List.nil_sublist _,by simp [val],by simp [moment]⟩
  | succ k ih =>
    have h := ih (by omega)
    rw [core,val,moment,unitWeight,Int.mul_one]
    split
    · next e =>
        have z : f k=0 := by rcases e with rfl|rfl; exact hf.2.1; exact hf.2.2
        simpa [z] using h
    · have rng := hf.1 k hk
      have := cgU_mono (by omega : k≤n)
      have cast : Early.R n k=((cgU n-cgU k : Nat):Int) := by unfold Early.R; omega
      rw [cast,subsets_cons]
      by_cases z : f k=0
      · left; simpa [z] using h
      by_cases e : f k=1
      · right; left; simpa [e] using h
      · have neg : f k= -1 := by omega
        right; right
        rw [neg,Int.neg_one_mul,show val n f k + -((cgU n-cgU k:Nat):Int) + ↑(cgU n-cgU k)=val n f k by omega,
          show moment f unitWeight k + -1 + 1=moment f unitWeight k by omega]; exact h

theorem gap_subsets {m n : Nat} (hm : 1≤m) (kn : JungEntry.K m≤n) (b : Int) :
    GapAt m n b ↔
    ∃ A B : List Nat, A.Sublist (core n n) ∧ B.Sublist (core n n) ∧
      JungEntry.y n m + A.sum = (cgU n-JungEntry.delta m) + B.sum ∧
      (A.length:Int)-B.length=b := by
  have y := (gap_value_full hm kn).1
  constructor
  · rintro ⟨f,⟨a,v⟩,c⟩
    obtain ⟨A,B,ha,hb,eq,card⟩ := counted_realize a n (by omega)
    exact ⟨A,B,ha,hb,by omega,by omega⟩
  · rintro ⟨A,B,ha,hb,eq,card⟩
    obtain ⟨f,a,v,c,_⟩ := counted_lift (Nat.le_refl n) (t:= -GapRollback.target m) (b:=b)
      ⟨A,B,ha,hb,by omega,card⟩
    exact ⟨f,⟨a,v⟩,c⟩

#print axioms subsets_cons
#print axioms counted_lift
#print axioms counted_realize
#print axioms gap_subsets
end CGGap
