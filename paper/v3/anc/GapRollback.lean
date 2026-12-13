import Early

namespace GapRollback
open ConwayGuy JungEntry JungPersistence Early

/-- Orientation used by Persistence: the signed sum of the retained row is -gap. -/
def Gap (n : Nat) (d : Int) (f : Sign) := Admissible n f ∧ val n f n = -d

def backOne (n : Nat) (f : Sign) := changeAt f (p n) (f n)

theorem expand (f : Sign) (n j : Nat) :
    val n f j = moment f unitWeight j * weight n - moment f weight j := by
  induction j with
  | zero => simp [val,moment]
  | succ j ih =>
    rw [val,ih,moment,moment]
    simp only [unitWeight,weight,Early.R,Int.mul_one,Int.mul_sub,Int.add_mul]
    omega

theorem residual {n : Nat} (hn : 7≤n) (f : Sign) :
    val (n+1) f (n+1) - val n (backOne n f) n =
    moment f unitWeight n * (weight n - weight (p n)) := by
  have lt := (pointer hn).2.1
  have recu := cgU_rec_add (by omega : 2≤n+1)
  rw [Nat.add_sub_cancel] at recu
  have e : Early.R (n+1) n=Early.R n (p n) := by unfold Early.R p; omega
  have r : weight (n+1)=weight n+(weight n-weight (p n)) := by unfold weight p; omega
  unfold backOne
  rw [val,update,if_pos lt,e,expand f (n+1) n,expand f n n,r,Int.mul_add]
  omega

theorem rollback_iff {n : Nat} {d : Int} {f : Sign} (hn : 7≤n) (h : Gap (n+1) d f) :
    Gap n d (backOne n f) ↔
    moment f unitWeight (n+1)=f n ∧ -1≤f (p n)+f n ∧ f (p n)+f n≤1 := by
  obtain ⟨⟨sm,z,t⟩,v⟩ := h
  obtain ⟨lo,lt,_⟩ := pointer hn
  have id := residual hn f
  have pos : weight n - weight (p n) ≠ 0 := by
    have := cgU_strictMono lt
    unfold weight; omega
  rw [moment,show unitWeight n=1 by rfl,Int.mul_one]
  constructor
  · rintro ⟨⟨s,_,_⟩,w⟩
    have zero : moment f unitWeight n * (weight n - weight (p n))=0 := by omega
    have := (Int.mul_eq_zero.mp zero).resolve_right pos
    exact ⟨by omega,by simpa [backOne,changeAt] using s (p n) lt⟩
  · rintro ⟨bias,bounds⟩
    have b0 : moment f unitWeight n=0 := by omega
    rw [b0,Int.zero_mul] at id
    refine ⟨⟨?_,?_,?_⟩,by omega⟩
    · intro i hi
      by_cases e : i=p n
      · subst i; simpa [backOne,changeAt] using bounds
      · simpa [backOne,changeAt,e] using sm i (by omega)
    · simp [backOne,changeAt,show 0≠p n by omega,z]
    · simp [backOne,changeAt,show 2≠p n by omega,t]

def target (m : Nat) := 2*weight (K m)-50

/-- At the last pre-threshold dimension the reverse pivot is K(m)+1.
No pivot, tail, or bias assumption on the candidate. -/
theorem last_step {m : Nat} (hm : 6≤m) {f : Sign}
    (h : Gap (N m-1) (target m) f) :
    Gap (N m-2) (target m) (backOne (N m-2) f) ↔
      moment f unitWeight (N m-1)=f (N m-2) ∧
      -1≤f (K m+1)+f (N m-2) ∧ f (K m+1)+f (N m-2)≤1 := by
  have e : N m=K (m+1)+4 := by simp [N,show m≠1 by omega]
  have := base (m+1)
  have hn : 7≤N m-2 := by omega
  have pivot : p (N m-2)=K m+1 := by
    unfold p
    rw [show N m-2+1=K (m+1)+3 by omega]
    exact (pointers m).2.2
  rw [show N m-1=N m-2+1 by omega] at h ⊢
  rw [rollback_iff hn h,pivot]

theorem first_gap_obstruction {m : Nat} (hm : 6≤m) {f : Sign}
    (h : Gap (N m-1) (target m) f)
    (earliest : ∀ j, E m≤j → j<N m-1 → ∀ u, ¬ Gap j (target m) u)
    (bias : moment f unitWeight (N m-1)=1)
    (last : f (N m-2)=1) : f (K m+1)=1 := by
  have e : N m=K (m+1)+4 := by simp [N,show m≠1 by omega]
  rw [JungEntry.next] at e
  have bound := h.1.1 (K m+1) (by omega)
  have no := earliest (N m-2) (by unfold E; omega) (by omega) (backOne (N m-2) f)
  rw [last_step hm h] at no
  omega

theorem gap_value {m n : Nat} (he : E m ≤ n) :
    (y n m : Int) - ((cgU n-delta m : Nat) : Int) = target m := by
  have lower := cgU_mono (base m)
  have upper := cgU_mono (show K m ≤ n by unfold E at he; omega)
  have six : cgU 6=24 := by decide
  unfold y delta target weight
  omega

theorem witness_back_iff {m : Nat} (hm : 6≤m) {f : Sign}
    (w : Witness (N m-1) (target m) f) :
    Gap (N m-2) (target m) (backOne (N m-2) f) ↔ f (K m+1)≤0 := by
  have e : N m=K (m+1)+4 := by simp [N,show m≠1 by omega]
  have hp : p (N m-1)=K m+2 := by
    unfold p
    rw [show N m-1+1=K (m+1)+4 by omega]
    exact (ptr4 m).1
  rw [JungEntry.next] at e
  have last := w.tail (N m-2) (by omega) (by omega)
  have h : Gap (N m-1) (target m) f := by
    refine ⟨⟨w.range,w.omit0,w.omit2⟩,?_⟩
    rw [expand,w.bias,Int.one_mul]
    have := w.value
    omega
  rw [last_step hm h,w.bias,last]
  have := w.range (K m+1) (by omega)
  omega

#print axioms witness_back_iff
#print axioms gap_value
#print axioms first_gap_obstruction
#print axioms residual
#print axioms rollback_iff
#print axioms last_step
end GapRollback
