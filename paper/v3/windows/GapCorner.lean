import GapPrefixRows
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy JungPersistence

/-- On the half-open interval [a,n), change from +1 to -1 at c. -/
def Corner (a c n : Nat) (f : Sign) : Prop :=
  ∀ i, a≤i → i<n → f i=(if i<c then 1 else -1)

def splitSign (c : Nat) : Sign := fun i => if i<c then 1 else -1
def charge (c : Nat) : Sign := fun i => 2*weight i-(2*weight c-1)

/-- A strictly increasing integral weight gives a separating linear
functional, using an odd threshold between two doubled weights. -/
theorem charge_step {i c : Nat} {x : Int} (lo : -1≤x) (hi : x≤1) :
    splitSign c i * charge c i ≤ x * charge c i ∧
    (splitSign c i * charge c i = x * charge c i → x=splitSign c i) := by
  unfold splitSign
  by_cases l : i<c
  · have u : charge c i<0 := by
      have := cgU_strictMono l
      unfold charge weight; omega
    rw [if_pos l,Int.one_mul]
    by_cases e : x=1
    · rw [e,Int.one_mul]; simp
    have := Int.mul_nonneg_of_nonpos_of_nonpos (by omega : x≤0) (by omega : charge c i≤0)
    omega
  · have u : 0<charge c i := by
      have := cgU_mono (by omega : c≤i)
      unfold charge weight; omega
    rw [if_neg l,Int.neg_one_mul]
    by_cases e : x= -1
    · rw [e,Int.neg_one_mul]; simp
    have := Int.mul_nonneg (by omega : 0≤x) (by omega : 0≤charge c i)
    omega

theorem charge_prefix {a n c : Nat} {f : Sign} (le : a≤n)
    (sm : Early.Small n f) :
    let v := moment (splitSign c) (charge c) n - moment (splitSign c) (charge c) a
    let w := moment f (charge c) n - moment f (charge c) a
    v≤w ∧ (v=w → Corner a c n f) := by
  induction le with
  | refl => exact ⟨by omega,fun _ _ l u => by omega⟩
  | @step n le ih =>
    obtain ⟨bound,eq⟩ := ih (fun i hi => sm i (by omega))
    obtain ⟨l,u⟩ := sm n (by omega)
    obtain ⟨local_,ext⟩ := charge_step (i:=n) (c:=c) l u
    dsimp only
    rw [moment,moment]
    refine ⟨by omega,?_⟩
    intro e i lo hi
    by_cases x : i=n
    · subst i; exact ext (by omega)
    · exact eq (by omega) _ lo (by omega)

theorem charge_eq (n c : Nat) (f : Sign) :
    moment f (charge c) n =
      2*moment f weight n - moment f unitWeight n*(2*weight c-1) := by
  induction n with
  | zero => simp [moment]
  | succ n ih =>
    rw [moment,ih,moment,moment,unitWeight,Int.mul_one,charge,Int.mul_sub (f n) (2*weight n) (2*weight c-1),
      Int.mul_add,Int.add_mul,←Int.mul_assoc (f n) 2,Int.mul_comm (f n) 2,Int.mul_assoc 2 (f n)]
    omega

theorem corner_iff {a c n : Nat} {f : Sign} (le : a≤n) (sm : Early.Small n f) :
    Corner a c n f ↔
    (moment f unitWeight n - moment f unitWeight a =
        moment (splitSign c) unitWeight n - moment (splitSign c) unitWeight a ∧
     moment f weight n - moment f weight a =
        moment (splitSign c) weight n - moment (splitSign c) weight a) := by
  constructor
  · intro corner
    have aux (w : Sign) :
        moment f w n - moment f w a = moment (splitSign c) w n - moment (splitSign c) w a := by
      clear sm
      induction le with
      | refl => omega
      | @step n le ih =>
        have x := ih (fun i l u => corner _ l (by omega))
        rw [moment,moment,show f n=splitSign c n from corner _ le (by omega)]; omega
    exact ⟨aux _,aux _⟩
  · rintro ⟨count,value⟩
    apply (charge_prefix (c:=c) le sm).2
    have e := congrArg (fun z : Int => z*(2*weight c-1)) count
    simp only [Int.sub_mul] at e
    simp only [charge_eq]; omega

theorem split_moments {a c n : Nat} (lo : a≤c) (hi : c≤n) :
    moment (splitSign c) unitWeight n - moment (splitSign c) unitWeight a =
        2*(c:Int)-a-n ∧
    moment (splitSign c) weight n - moment (splitSign c) weight a =
        2*P c-P a-P n := by
  induction hi with
  | refl =>
    induction lo with
    | refl => omega
    | @step c le ih =>
      have agree (i : Nat) (l : i<c) : splitSign (c+1) i=splitSign c i := by
        rw [splitSign,splitSign,if_pos l,if_pos (by omega : i<c+1)]
      have pre (i : Nat) (l : i<a) : splitSign (c+1) i=splitSign c i := agree i (Nat.lt_of_lt_of_le l le)
      simp only [Nat.succ_eq_add_one]
      rw [moment,moment_same agree,moment_same pre,moment,moment_same agree,moment_same pre,P]
      rw [show splitSign (c+1) c=1 by simp [splitSign],unitWeight,Int.one_mul,Int.one_mul]
      unfold weight at *; omega
  | @step n l ih =>
    simp only [Nat.succ_eq_add_one]
    rw [moment,moment,P,show splitSign c n= -1 by unfold splitSign; rw [if_neg (Nat.not_lt.mpr l)],
        unitWeight,Int.neg_one_mul,Int.neg_one_mul]
    unfold weight at *; omega

#print axioms charge_step
#print axioms charge_prefix
#print axioms charge_eq
#print axioms corner_iff
#print axioms split_moments
end CGGap
