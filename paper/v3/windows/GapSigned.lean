import GapWitness
import GapRollback

namespace CGGap
open BohmanWindow ConwayGuy DigitTransfer JungPersistence

/-- Put digit 1+f on retained slots and digit zero at 0 and 2. -/
theorem digitize {n : Nat} {f : Sign} (a : Early.Admissible n f) :
    Z n (retained n+moment f weight n) ((slots n:Int)+moment f unitWeight n) := by
  induction n with
  | zero => exact ⟨0,0,Rep.nil,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨bounds,h0,h2⟩ := a
    obtain ⟨q,t,r,w,c⟩ := ih ⟨fun i le => bounds i (by omega),h0,h2⟩
    unfold retained at w ⊢
    by_cases skip : n=0 ∨ n=2
    · have z : f n=0 := by rcases skip with rfl|rfl; exact h0; exact h2
      refine ⟨q,t,pad r (Nat.le_succ n),?_,?_⟩
      · simpa [mass,skip,moment,z] using w
      · simpa [slots,skip,moment,z] using c
    · have := bounds n (by omega)
      let d : Nat := (f n+1).toNat
      have hd : (d:Int)=f n+1 := by unfold d; omega
      refine ⟨_,_,Rep.step (d:=d) r (by omega) (by omega),?_,?_⟩
      · rw [mass,if_neg skip,moment,Int.natCast_add,Int.natCast_mul,hd,Int.add_mul,Int.one_mul]
        unfold weight at *
        omega
      · rw [slots,if_neg skip,moment]
        simp only [unitWeight,Int.mul_one] at *
        omega

theorem moment_same {f u : Sign} {n : Nat} (eq : ∀ i, i<n → f i=u i) (w : Sign) :
    moment f w n=moment u w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [moment,moment,ih (fun i lt => eq i (by omega)),eq n (by omega)]

theorem realize_rep {n q t : Nat} (h : Rep cgU n q t) :
    ∃ f : Sign, Early.Admissible n f ∧
      (q:Int)=retained n+moment f weight n ∧
      (t:Int)=(slots n:Int)+moment f unitWeight n := by
  induction h with
  | nil =>
    exact ⟨fun _ => 0,⟨by intro i hi; omega,rfl,rfl⟩,rfl,rfl⟩
  | @step i q t d prev small skipped ih =>
    obtain ⟨f,⟨bounds,h0,h2⟩,eq,ct⟩ := ih
    unfold retained at eq ⊢
    by_cases skip : i=0 ∨ i=2
    · have z : f i=0 := by rcases skip with rfl|rfl; exact h0; exact h2
      refine ⟨f,⟨?_,h0,h2⟩,?_,?_⟩
      · intro j lt
        by_cases e : j=i
        · subst j; omega
        exact bounds j (by omega)
      · simpa [mass,skip,moment,z,skipped skip] using eq
      · simpa [slots,skip,moment,z,skipped skip] using ct
    · let u : Sign := fun j => if j=i then (d:Int)-1 else f j
      have agree (j : Nat) (hj : j<i) : u j=f j := if_neg (by omega)
      have z : u i=(d:Int)-1 := if_pos rfl
      refine ⟨u,⟨?_,(agree 0 (by omega)).trans h0,?_⟩,?_,?_⟩
      · intro j lt
        by_cases e : j=i
        · subst j; omega
        rw [agree j (by omega)]; exact bounds j (by omega)
      · simpa [u,show 2≠i by omega] using h2
      · rw [mass,if_neg skip,moment,moment_same agree,z,Int.sub_mul,Int.one_mul,
          Int.natCast_add,Int.natCast_mul]
        unfold weight at *
        omega
      · rw [slots,if_neg skip,moment,moment_same agree,z]
        simp only [unitWeight,Int.mul_one] at *
        omega

theorem digits_iff (n : Nat) (w b : Int) :
    Z n (retained n+w) ((slots n:Int)+b) ↔
    ∃ f : Sign, Early.Admissible n f ∧ moment f weight n=w ∧ moment f unitWeight n=b := by
  constructor
  · rintro ⟨q,t,r,eq,ct⟩
    obtain ⟨f,a,v,u⟩ := realize_rep r
    exact ⟨f,a,by omega,by omega⟩
  · rintro ⟨f,a,rfl,rfl⟩
    exact digitize a

#print axioms digitize
#print axioms realize_rep
#print axioms digits_iff
end CGGap
