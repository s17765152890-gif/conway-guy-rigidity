import GapStrata
namespace CGGap
open BohmanWindow ConwayGuy JungPersistence PairCode

theorem binom_pos {n k : Nat} (h : k≤n) : 0<binom n k := by
  induction n generalizing k with
  | zero => rw [show k=0 by omega]; decide
  | succ n ih =>
    cases k with
    | zero => rw [binom]; decide
    | succ k =>
      have := ih (by omega : k≤n)
      rw [binom]; omega

theorem ballot_pos {h t i : Nat} (lh : 1≤h) (hh : h≤2) (hi : h≤i) (le : i≤t+4) :
    0<ballot h t i := by
  induction t generalizing i with
  | zero =>
    rw [ballot,if_pos hi,if_neg (by omega : ¬5≤i),binom.eq_1]; decide
  | succ t ih =>
    induction i with
    | zero => omega
    | succ i rec =>
      rw [ballot_next lh hh]
      by_cases small : i<h
      · have a : ballot h (t+1) i=0 := by rw [ballot,if_neg (by omega)]
        rw [a,Int.zero_add]; exact ih hi (by omega)
      have b := rec (by omega) (by omega)
      by_cases top : i+1=t+5
      · have e : ballot h t (i+1)=0 := by rw [top,ballot_boundary hh]
        rw [e,Int.add_zero]; exact b
      have := ih (i:=i+1) hi (by omega)
      omega

theorem reflect_pos (t : Nat) : 0<reflCount t 1 ∧ 0<reflCount t 2 := by
  have a := ballot_pos (by decide : 1≤2) (by decide) (by omega : 2≤t+4) (Nat.le_refl _)
  have b := ballot_pos (by decide : 1≤1) (by decide) (by omega : 1≤t+4) (Nat.le_refl _)
  rw [ballot_end (by decide : 1≤2) (by decide)] at a
  rw [ballot_end (by decide : 1≤1) (by decide)] at b
  exact ⟨a,b⟩

theorem binom_weight {v : Int} (p : 0<v) (n k : Nat) :
    0<(binom n k:Int)*v ↔ k≤n := by
  constructor
  · intro h
    by_cases e : k≤n
    · exact e
    rw [(binom_diag n).2 k (by omega),Int.natCast_zero,Int.zero_mul] at h
    omega
  · intro h
    exact Int.mul_pos (by have := binom_pos h; omega) p

theorem class_positive {m : Nat} (hm : 2≤m) (k b : Nat) :
    0<(strata m k b).length ↔
      (b=2*m+7 ∧ k≤T m-1) ∨ (b=2*m+8 ∧ k≤T m-3) := by
  have eq := class_profile hm k b
  obtain ⟨p,q⟩ := reflect_pos (m-2)
  have low := binom_weight (Int.add_pos p q) (T m-1) k
  have high := binom_weight q (T m-3) k
  split at eq <;> split at eq <;> omega

/-- Exact joint feasibility for intersection size k and reduced size b
on the side of x. All bounds include the endpoints. -/
theorem class_iff {m : Nat} (hm : 1≤m) (k b : Nat) :
    (∃ A B : List Nat, IsCollision m A B ∧ JungEntry.y (N m) m∈A ∧
       shared (A,B)=k ∧ A.length=b+k+1 ∧ B.length=b+k) ↔
    if m=1 then b=9 ∧ k≤1 else
      (b=2*m+7 ∧ k≤T m-1) ∨ (b=2*m+8 ∧ k≤T m-3) := by
  have iff : (∃ A B : List Nat, IsCollision m A B ∧ JungEntry.y (N m) m∈A ∧
       shared (A,B)=k ∧ A.length=b+k+1 ∧ B.length=b+k) ↔ 0<(strata m k b).length := by
    constructor
    · rintro ⟨a,d,h⟩; exact List.length_pos_of_mem ((strata_iff hm k b).mpr h)
    intro p
    cases eq : strata m k b with
    | nil => rw [eq] at p; contradiction
    | cons pair tail =>
      obtain ⟨a,d⟩ := pair
      exact ⟨a,d,(strata_iff hm k b).mp (by rw [eq]; exact List.mem_cons_self)⟩
  rw [iff]; split
  · next e =>
    subst m
    rw [class_first]
    by_cases h : k≤1
    · have := binom_pos h; split <;> omega
    rw [(binom_diag 1).2 k (by omega)]; split <;> omega
  exact class_positive (by omega) k b

#print axioms binom_pos
#print axioms ballot_pos
#print axioms reflect_pos
#print axioms binom_weight
#print axioms class_positive
#print axioms class_iff
end CGGap
