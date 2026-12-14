import GapMirror
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy DigitTransfer

def Ramp (v : Vec) (m i : Nat) : Prop :=
  v m=1 ∧ v (i+1)=v (i+2) ∧
  ∀ j, i≤j → j<m → j≠i+1 → v j-v (j+1)= -1

/-- Encode the residual by using an isolated one at i+1 and a two at m.
The generating path is linear above i except for one level step. -/
theorem to_ramp {i m q t : Nat} {s δ : Int} (hi : 3≤i) (small : i+2≤m)
    (r : Rep cgU i q t)
    (w : (q:Int)+cgU (i+1)=E m-50*s) (ct : (t:Int)=(m:Int)-4+δ) :
    ∃ v, Free m v ∧ v 1=δ ∧ dot m v= -50*s ∧ Ramp v m i := by
  obtain ⟨y,first,pin,st,tail,wt⟩ := encode r m (by omega)
  let z : Vec := fun j => ((if j≤i then i else j):Nat) - (m:Int) + 1 +
    (if j≤i+1 then (1:Int) else 0)
  let v : Vec := fun j => y j + z j
  have below (j : Nat) (hj : j≤i) : z j=(i:Int)-m+2 := by
    simp [z,hj,show j≤i+1 by omega]; omega
  have over (j : Nat) (hj : i≤j) : z j=(j:Int)-m+1+(if j≤i+1 then 1 else 0) := by
    by_cases e : j≤i
    · rw [show j=i by omega]; simp [z]
    · simp [z,e]
  have ramp : Ramp v m i := by
    unfold Ramp v
    refine ⟨?_,?_,?_⟩
    · rw [tail m (by omega),over m (by omega),if_neg (by omega : ¬m≤i+1)]; omega
    · rw [tail (i+1) (by omega),tail (i+2) (by omega),over _ (by omega),over _ (by omega),
        if_pos (by omega : i+1≤i+1),if_neg (by omega : ¬i+2≤i+1)]
      omega
    · intro j lo upper notlevel
      rw [tail j lo,tail (j+1) (by omega),over _ lo,over _ (by omega)]
      split <;> split <;> omega
  have step (j : Nat) (lo : 1≤j) (up : j<m) : UnitStep (v j-v (j+1)) := by
    by_cases h : j<i
    · unfold v
      rw [below j (by omega),below (j+1) h]
      have ⟨p,q⟩ := st j lo up
      unfold UnitStep; omega
    by_cases e : j=i+1
    · subst j; rw [ramp.2.1]; simp [UnitStep]
    rw [ramp.2.2 j (by omega) up e]; unfold UnitStep; decide
  have fv : Free m v := by
    refine ⟨?_,step⟩
    unfold v
    rw [below 2 (by omega),below 3 hi,pin]
  have eq (j : Nat) (l : i≤j) (u : j≤m) :
      dot j v = dot j y + z j * (cgU j:Int) - (P j-P i) +
        (if i+1<j then (cgU (i+1):Int) else 0) := by
    induction l with
    | refl =>
      have e : dot i v=dot i (raise y i (z i)) := by
        apply total_congr
        intro k _ hk
        simp [v,raise,hk,below k hk,below i (Nat.le_refl _)]
      rw [e,raise_dot _ (Nat.le_refl i)]; simp [show ¬i+1<i by omega]
    | @step j l ih =>
      change i≤j at l
      change dot (j+1) v=dot (j+1) y + z (j+1)*(cgU (j+1):Int) - (P (j+1)-P i) +
        (if i+1<j+1 then (cgU (i+1):Int) else 0)
      have old := ih (by omega)
      have inc : z (j+1)=z j+(if j=i+1 then 0 else 1) := by
        rw [over _ (by omega : i≤j+1),over _ l]
        split <;> split <;> split <;> omega
      rw [dot_step,dot_step,old,show v (j+1)=y (j+1)+z (j+1) by rfl,Int.add_mul (y (j+1)) (z (j+1)),d,
        Nat.add_sub_cancel,Int.mul_sub (z (j+1)),P.eq_2 j,inc]
      by_cases level : j=i+1
      · subst j
        simp only [ite_true,if_pos rfl,Int.add_zero,if_neg (by omega : ¬i+1<i+1),
          if_pos (by omega : i+1<i+1+1)]
        omega
      · rw [if_neg level,Int.add_mul (z j) 1,Int.add_mul (z j) 1,Int.one_mul,Int.one_mul]
        split <;> split <;> omega
  have endz : z m=1 := by rw [over _ (by omega : i≤m),if_neg (by omega : ¬m≤i+1)]; omega
  have cnt := CDescent.slot_count hi
  refine ⟨v,fv,?_,?_,ramp⟩
  · unfold v; rw [below 1 (by omega)]; omega
  · rw [eq m (by omega) (by omega),endz,Int.one_mul,if_pos (by omega : i+1<m)]
    have e1 := mass_full hi
    have e2 := mass_full (by omega : 3≤m)
    unfold E at w; omega

#print axioms to_ramp
end CGGap
