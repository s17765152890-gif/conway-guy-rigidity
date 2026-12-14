import GapSupportLaw
namespace CGGap
open BohmanWindow ConwayGuy JungPersistence

def rowFormula (m : Nat) : Int :=
  if m=1 then 1 else reflCount (m-2) 1+2*reflCount (m-2) 2
def pairFormula (m : Nat) : Int :=
  if m=1 then 2 else (2:Int)^(T m-3)*(4*reflCount (m-2) 1+5*reflCount (m-2) 2)

/-- At the first collision each unordered pair is counted once, with the
larger of the two new terms on its first side. All multiplicities refer to
the subset sums of the actual replacement list. -/
theorem first_statistics {m : Nat} (hm : 1≤m) :
    let n := N m
    let s := sums (replacement m n)
    (startWords m).Nodup ∧ ((startWords m).length:Int)=rowFormula m ∧
    (∀ f, word f n∈startWords m ↔ GapRollback.Gap n (GapRollback.target m) f) ∧
    (collisionPairs m).Nodup ∧ ((collisionPairs m).length:Int)=pairFormula m ∧
    (∀ A B, (IsCollision m A B ↔ (A,B)∈collisionPairs m ∨ (B,A)∈collisionPairs m) ∧
      ¬((A,B)∈collisionPairs m ∧ (B,A)∈collisionPairs m)) ∧
    (doubleValues m n).Nodup ∧ ((doubleValues m n).length:Int)=pairFormula m ∧
    (supportValues m n).Nodup ∧ ((supportValues m n).length:Int)=(2:Int)^n-pairFormula m ∧
    ∀ x, (x∈doubleValues m n ↔ s.count x=2) ∧
      (x∈supportValues m n ↔ x∈s) ∧ s.count x≤2 := by
  have kn := (bias_thresholds_ordered hm).1
  obtain ⟨dv,sv,p⟩ := values_spec hm (Nat.le_of_lt kn)
  have a : (startCount m:Int)=rowFormula m := by
    by_cases e : m=1
    · subst m; rfl
    rw [rowFormula,if_neg e,start_closed (by omega)]
  have b : (expandedCount m:Int)=pairFormula m := by
    by_cases e : m=1
    · subst m; rw [expanded_first]; rfl
    rw [pairFormula,if_neg e,expanded_closed (by omega)]
  have c : ((supportValues m (N m)).length:Int)=(2:Int)^(N m)-pairFormula m := by
    by_cases e : m=1
    · subst m; rw [number_distinct hm,expanded_first]; decide +kernel
    rw [pairFormula,if_neg e,support_closed (by omega)]
  exact ⟨start_words_nodup hm,by rwa [start_length hm],fun _ => start_word_iff hm,
    pairs_nd hm,by rwa [collisionPairs,List.length_map,PairCode.corePairs_length],
    fun _ _ => pairs_orientation hm,dv,by rwa [number_doubled hm],sv,c,p⟩

theorem formulas_eight :
    [1,2,3,4,5,6,7,8].map rowFormula=[1,3,11,37,124,420,1441,5005] ∧
    [1,2,3,4,5,6,7,8].map pairFormula=
      [2,9,256,13568,1441792,310640640,135828340736,120379343372288] := by
  decide +kernel

#print axioms first_statistics
#print axioms formulas_eight
end CGGap
