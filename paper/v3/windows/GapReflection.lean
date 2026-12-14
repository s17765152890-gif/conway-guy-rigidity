import GapBranchMass
namespace CGGap
open BohmanWindow ConwayGuy JungPersistence

def rootScore (w : List Int → Nat) (t i : Nat) : Int :=
  (w (word rootA 10):Int)*ballot 2 t i+
  ((w (word rootB 10):Int)+w (word rootC 10))*ballot 1 t i

theorem rootScore_next (w : List Int → Nat) (t i : Nat) :
    rootScore w (t+1) (i+1)=rootScore w t (i+1)+rootScore w (t+1) i := by
  unfold rootScore
  rw [ballot_next (by decide : 1≤2) (by decide),ballot_next (by decide : 1≤1) (by decide),
    Int.mul_add,Int.mul_add _ (ballot 1 (t+1) i)]; omega

theorem score_base (w : List Int → Nat) (i : Nat) (hi : i≤5) :
    (score w 5 (K 5-i):Int)=rootScore w 0 i := by
  have check : ∀ i : Fin 6,
      ((trees 5 (15-i.val)).map (fun u => word u 10))=
        (if i.val=0 ∨ i.val=5 then [] else if i.val=1 then [word rootB 10,word rootC 10]
         else [word rootA 10,word rootB 10,word rootC 10]) := by decide +kernel
  have x := check ⟨i,by omega⟩
  change (trees 5 (K 5-i)).map (fun u => word u 10)=
    (if i=0 ∨ i=5 then [] else if i=1 then [word rootB 10,word rootC 10]
     else [word rootA 10,word rootB 10,word rootC 10]) at x
  unfold score
  rw [←tally_map w (fun u => word u 10),x]
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl <;> simp [rootScore,ballot,binom,tally]

theorem score_reflected (w : List Int → Nat) (t i : Nat) (hi : i≤t+5) :
    (score w (t+5) (K (t+5)-i):Int)=rootScore w t i := by
  induction t generalizing i with
  | zero => exact score_base w i hi
  | succ t ih =>
    change i≤t+6 at hi
    change (score w (t+6) (K (t+6)-i):Int)=rootScore w (t+1) i
    have s := (sizes (by omega : 5≤t+6)).2.1
    have g : H (t+6)=K (t+5) := rfl
    by_cases b : i=t+6
    · subst i
      rw [score_low w (by omega) (Or.inl (by omega))]
      unfold rootScore
      rw [ballot_boundary (by decide : 2≤2) (t+1),ballot_boundary (by decide : 1≤2) (t+1),
        Int.mul_zero,Int.mul_zero]; rfl
    have limit : i≤t+5 := by omega
    clear hi b
    induction i with
    | zero =>
      rw [score_low w (by omega) (Or.inr (by omega))]
      simp [rootScore,ballot]
    | succ i same =>
      change i+1≤t+5 at limit
      have hl : H (t+6)<K (t+6)-(i+1) := by omega
      have k : K (t+6)-(i+1)<K (t+6) := by omega
      have eq := score_peel w (by omega : 5≤t+5+1) hl k
      rw [show K (t+6)-(i+1)-(t+5+1)=K (t+5)-(i+1) by omega,
        show K (t+6)-(i+1)+1=K (t+6)-i by omega] at eq
      change (score w (t+6) (K (t+6)-(i+1)):Int)=rootScore w (t+1) (i+1)
      rw [eq,Int.natCast_add,ih (i+1) limit,same (by omega),rootScore_next]

theorem reflection (w : List Int → Nat) (t : Nat) :
    (score w (t+5) (H (t+5)+1):Int)=
      (w (word rootA 10):Int)*reflCount t 1+
      ((w (word rootB 10):Int)+w (word rootC 10))*reflCount t 2 := by
  have s := (sizes (by omega : 5≤t+5)).2.1
  have h := score_reflected w t (t+4) (by omega)
  rw [show K (t+5)-(t+4)=H (t+5)+1 by omega,rootScore,
      ballot_end (by decide : 1≤2) (by decide),
      ballot_end (by decide : 1≤1) (by decide)] at h
  exact h

theorem start_closed {m : Nat} (hm : 2≤m) :
    (startCount m:Int)=reflCount (m-2) 1+2*reflCount (m-2) 2 := by
  have s := reflection (fun _ => 1) (m-2)
  rw [show m-2+5=m+3 by omega,score,tally_one] at s
  rw [←start_length (by omega : 1≤m),startWords,startList,if_neg (by omega),List.length_map,
    List.length_map,s]
  omega

#print axioms rootScore_next
#print axioms score_base
#print axioms score_reflected
#print axioms reflection
#print axioms start_closed
end CGGap
