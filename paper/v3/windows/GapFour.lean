import GapWide
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy DigitTransfer

/-- The corrected path inserts a virtual copy of u[H] even if the real
digit there is already 2. Its suffix sum can drop by 2 exactly at H. -/
theorem D_long {r : Nat} (hr : 6≤r) :
    ¬Z (L r) (DWeight r) ((L r:Int)-2) := by
  rintro ⟨q,t,hit,w,ct⟩
  obtain ⟨a,k,l⟩ := sizes (by omega : 5≤r)
  obtain ⟨_,_,b,d⟩ := weights (by omega : 5≤r)
  unfold E at b
  obtain ⟨v,bias,pin,st,tail,dt⟩ := encode hit (L r) (Nat.le_refl _)
  let y := raise (raise v (L r) 1) (H r) 1
  have value (i : Nat) (le : i≤L r) :
      y i=v i+1+(if i≤H r then 1 else 0) := by simp [y,raise,le]
  have first : y 1=2 := by
    rw [value 1 (by omega),if_pos (by omega : 1≤H r),bias,CDescent.slot_count (by omega)]
    omega
  have wide : Wide (L r) (H r) y := by
    refine ⟨?_,?_,?_⟩
    · rw [value 2 (by omega),value 3 (by omega),pin,if_pos (by omega : 2≤H r),
        if_pos (by omega : 3≤H r)]
    · rw [first]; exact ⟨by decide,by decide,1,by decide⟩
    · intro i lo hi
      have ⟨lb,ub⟩ := st i lo hi
      rw [value i (by omega),value (i+1) hi]
      by_cases left : i<H r
      · rw [if_pos (by omega : i≤H r),if_pos (by omega : i+1≤H r),if_neg (by omega : i≠H r)]
        omega
      by_cases equal : i=H r
      · rw [if_pos (by omega : i≤H r),if_neg (by omega : ¬i+1≤H r),if_pos equal]
        omega
      rw [if_neg (by omega : ¬i≤H r),if_neg (by omega : ¬i+1≤H r),if_neg equal]
      omega
  have last : 0<y (L r) := by
    rw [value _ (by omega),if_neg (by omega : ¬L r≤H r),tail _ (by omega)]
    decide
  apply wide_gap hr wide last
  left; unfold y
  rw [raise_dot _ (by omega : H r≤L r),raise_dot v (Nat.le_refl _),Int.one_mul,Int.one_mul]
  omega

theorem D_absent {r : Nat} (hr : 6≤r) :
    ¬Z (K r) (DWeight r) ((K r:Int)+r-1) := by
  intro h
  obtain ⟨_,_,l⟩ := sizes (by omega : 5≤r)
  apply D_long hr
  apply Z.change (h.pad (by omega : K r≤L r)) rfl
  omega

/-- All four residual alternatives of the negative-bias late-gap reduction. -/
theorem four_absent {r : Nat} (hr : 6≤r) :
    ¬Z (H r+2) (AWeight r) ((L r:Int)-2) ∧
    ¬Z (K r) (BWeight r) ((L r:Int)-1) ∧
    ¬Z (H r+1) (retained (H r)-50) ((H r:Int)-4) ∧
    ¬Z (K r) (DWeight r) ((K r:Int)+r-1) := by
  obtain ⟨_,k,_⟩ := sizes (by omega : 5≤r)
  refine ⟨A_absent (by omega),B_absent (by omega),?_,D_absent hr⟩
  intro h
  exact C_late (by omega : 5≤r) (h.pad (by omega))

#print axioms D_long
#print axioms D_absent
#print axioms four_absent
end CGGap
