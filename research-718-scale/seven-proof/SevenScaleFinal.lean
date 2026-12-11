import SerialLink143c164
import SerialCore126
import SerialCore130
import SerialCore131
import SplitVerified137
import SerialCore183
import SerialCore189
import SerialCore203
import SplitVerified209
import SerialCore221
import SerialCore293
import SplitVerified314
namespace SevenProof
open Lower
set_option maxRecDepth 20000
/-- Every enumeration of an eleven-element set of positive integers satisfies
the conclusion if its maximum is 718, exactly seven seed elements occur,
and the sums of its subsets are pairwise distinct. -/
theorem seven_retained_forces_scale {A : List Nat}
    (distinct : A.Nodup) (size : A.length = 11)
    (positive : ∀ a ∈ A, 0 < a)
    (attains : 718 ∈ A) (upper : ∀ a ∈ A, a ≤ 718)
    (retained : (seed.filter A.contains).length = 7)
    (distinct_sums : (sums A).Nodup) :
    148 ∈ A ∧ 296 ∈ A ∧ 592 ∈ A := by
  apply forced_afterPilot _ distinct size attains positive upper retained distinct_sums
  apply SerialLink143c164.completes
  apply List.all_eq_true.mp
  have coverage : SerialLink143c164.remaining = [SerialCore126.k,SerialCore130.k,SerialCore131.k,SerialCore137.k,SerialCore183.k,SerialCore189.k,SerialCore203.k,SerialCore209.k,SerialCore221.k,SerialCore293.k,SerialCore314.k] := by decide
  simp only [coverage,List.all_cons,List.all_nil,Bool.true_and,SerialCore126.ok,SerialCore130.ok,SerialCore131.ok,SerialCore137.ok,SerialCore183.ok,SerialCore189.ok,SerialCore203.ok,SerialCore209.ok,SerialCore221.ok,SerialCore293.ok,SerialCore314.ok]
#print axioms seven_retained_forces_scale
end SevenProof
