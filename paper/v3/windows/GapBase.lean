import GapPath
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

/-- Backwards search on the last height x and weighted target w.
    The guards are necessary consequences of the exact prefix envelope. -/
def hits : Nat → Int → Int → Bool
  | 0, _, _ => false
  | 1, x, w => decide (w=x ∧ -4≤x ∧ x≤4 ∧ x%2=0)
  | n+2, x, w =>
      let r := w - x*(cgU (n+2):Int)
      if r > P (n+2) ∨ r < -P (n+2) then false else
        let z := w - x*d (n+2)
        hits (n+1) x z ||
          (decide (n+2≠3) && (hits (n+1) (x-1) z || hits (n+1) (x+1) z))

theorem hits_complete {v : Vec} {n : Nat} (hn : 1≤n) (hv : Path n v) :
    hits n (v n) (dot n v) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      obtain ⟨l,h,z,e⟩ := hv.bias
      rw [hits,decide_eq_true_eq]
      change (0:Int)+v 1*1=v 1 ∧ -4≤v 1 ∧ v 1≤4 ∧ v 1%2=0
      omega
    | succ k =>
      have ind := ih (by omega) (hv.restrict (by omega))
      have a := defect hv
      have b := defect hv.neg
      rw [negdot,Int.neg_mul] at b
      have f := hv.fixed
      have s := hv.step (k+1) (by omega) (by omega)
      change UnitStep (v (k+1)-v (k+2)) at s
      change dot (k+2) v-v (k+2)*(cgU (k+2):Int) ≤ P (k+2) at a
      change -dot (k+2) v - -(v (k+2)*(cgU (k+2):Int)) ≤ P (k+2) at b
      change hits (k+2) (v (k+2)) (dot (k+2) v) = true
      have eql : v (k+1)=v (k+2) ∨
          (k+2≠3 ∧ (v (k+1)=v (k+2)-1 ∨ v (k+1)=v (k+2)+1)) := by
        rcases s with ⟨lo,hi⟩
        by_cases z : k=1
        · subst k; exact Or.inl f
        · omega
      rw [hits]
      dsimp only
      rw [if_neg (by omega)]
      have ms : dot (k+2) v-v (k+2)*d (k+2)=dot (k+1) v := by rw [dot_step,Int.add_sub_cancel]
      rw [ms]
      simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      rcases eql with e|⟨ne,e|e⟩
      · exact Or.inl (by rwa [← e])
      · exact Or.inr ⟨ne,Or.inl (by rwa [← e])⟩
      · exact Or.inr ⟨ne,Or.inr (by rwa [← e])⟩

set_option maxHeartbeats 2000000 in
theorem small_check : hits 19 0 50=false := by decide +kernel

theorem short_gap {n : Nat} {v : Vec} (lo : 8≤n) (hi : n<19) (hv : Path n v)
    (ht : dot n v=50 ∨ dot n v= -50) : False := by
  have last := bounded_end hv lo ht
  let y : Vec := fun j => if j≤n then v j else 0
  have same (j : Nat) (h : j≤n) : y j=v j := by simp [y,h]
  have py : Path 19 y := by
    refine ⟨by rw [same 1 (by omega)]; exact hv.bias,?_,?_⟩
    · rw [same 2 (by omega),same 3 (by omega),hv.fixed]
    · intro i l _
      by_cases h : i<n
      · rw [same i (by omega),same (i+1) h]; exact hv.step i l h
      by_cases e : i=n
      · subst i; simpa [y,show ¬n+1≤n by omega] using last
      simp [y,show ¬i≤n by omega,show ¬i+1≤n by omega,UnitStep]
  have eq : dot 19 y=dot n v := by
    unfold dot
    have te : total (fun j => y j * d j) 19 =
        total (fun j => if j≤n then v j * d j else 0) 19 := by
      apply total_congr
      intro j _ _
      by_cases h : j≤n <;> simp [y,h]
    rw [te,cut,Nat.min_eq_right (by omega)]
  have tz : y 19=0 := by simp [y,show ¬19≤n by omega]
  rcases ht with t|t
  · have chk := hits_complete (by decide : 1≤19) py
    rw [eq,tz,t,small_check] at chk; contradiction
  · have chk := hits_complete (by decide : 1≤19) py.neg
    rw [negdot,eq,tz,t,Int.neg_zero,show -(-50:Int)=50 by decide,small_check] at chk
    contradiction

#print axioms short_gap
#print axioms small_check
#print axioms hits_complete
end CGGap
