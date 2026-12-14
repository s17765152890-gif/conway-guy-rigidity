import GapLate
namespace CGGap
open BohmanWindow ConwayGuy DigitTransfer

/-- The first two dimensions use the same five-count test after
trimming and, only at the first dimension, appending index K. -/
theorem late_one {r : Nat} (hr : 6≤r) : ¬Late r 1 := by
  rintro ⟨q,t,z,w,count⟩
  obtain ⟨h,k,l⟩ := sizes (by omega : 5≤r)
  have a := (late_id hr).1
  have b := (late_limits hr).2.1
  have y := trim (by omega : K r≤L r+1) (fun j hj => by have := cgU_mono hj; omega) z
  have s := Rep.step (d:=1) y (by decide) (by omega)
  apply B_long (by omega : 5≤r)
  have e := (weights (by omega : 5≤r)).2.1
  exact ⟨_,_,pad s (by omega),by rw [Nat.one_mul,Int.natCast_add]; omega,by omega⟩

theorem late_two {r : Nat} (hr : 6≤r) : ¬Late r 2 := by
  rintro ⟨q,t,z,w,count⟩
  obtain ⟨h,k,l⟩ := sizes (by omega : 5≤r)
  have a := (late_id hr).2.1
  have b := (late_limits hr).2.2.1
  have y := trim (by omega : L r≤L r+2) (fun j hj => by
    have := cgU_mono (by omega : K r+1≤j); omega) z
  exact B_long (by omega : 5≤r) ⟨_,_,y,by omega,by omega⟩

theorem late_three {r : Nat} (hr : 6≤r) : ¬Late r 3 := by
  rintro ⟨q,t,z,w,count⟩
  obtain ⟨h,k,l⟩ := sizes (by omega : 5≤r)
  obtain ⟨u,a,b,c⟩ := late_limits hr
  obtain ⟨_,x,y,_⟩ := late_id hr
  obtain ⟨km,eq,_,dr⟩ := weights (by omega : 5≤r)
  have recu := tri_double (by omega : 2≤r)
  change (cgU (K r+1):Int)+cgU (H r)=2*cgU (K r) at recu
  have low : 50≤mass cgU (H r) := by
    have mo (n : Nat) (hn : 10≤n) : 50≤mass cgU n := by
      induction hn with
      | refl => decide
      | step _ ih => rw [mass]; omega
    exact mo _ h
  let z0 := (AWeight r).toNat
  have v0 : (z0:Int)=AWeight r := by unfold z0; omega
  have sum : q=z0+cgU (K r)+cgU (K r+1) := by omega
  have ct : t=K r+r+1 := by omega
  have rk := CDescent.slot_count (by omega : 3≤K r)
  have y0 : 0≤X r := by
    have aux (n : Nat) : 0≤triangleMass n := by
      induction n with
      | zero => decide
      | succ n ih => rw [triangleMass]; omega
    unfold X; have := aux (r-2); omega
  let x0 := (X r).toNat
  have xv : (x0:Int)=X r := by unfold x0; omega
  have w0 : z0+cgU (K r)=mass cgU (K r)+cgU (H r)+x0 := by
    have eb : BWeight r=retained (K r)+cgU (H r)+X r := rfl
    unfold retained at eb; omega
  have km0 : mass cgU (K r)=cgU (K r)+mass cgU (H r)+x0-50 := by
    unfold retained at km; omega
  have form := normalize (u:=cgU) (k:=K r) (h:=H r) (r:=r)
    (n:=L r+2) (a:=cgU (K r)) (b:=cgU (K r+1)) (q:=z0) (d:=cgU (H r))
    (x:=x0) (by omega) (by omega) k (by omega) rfl rfl (by omega) km0 low rk w0
    (by omega) (by omega) (fun j hj => by have := cgU_mono (by omega : K r+2≤j); omega)
  rw [sum,ct] at z
  rcases form.mp z with old|cc|dd
  · exact late_two hr ⟨_,_,old,by omega,by omega⟩
  · exact C_untrimmed (by omega) cc
  · apply D_absent hr
    refine ⟨_,_,dd,?_,by omega⟩
    unfold DWeight retained; omega

theorem late_three_absent {r s : Nat} (hr : 6≤r) (lo : 1≤s) (hi : s≤3) : ¬Late r s := by
  rcases (show s=1 ∨ s=2 ∨ s=3 by omega) with rfl|rfl|rfl
  · exact late_one hr
  · exact late_two hr
  · exact late_three hr

#print axioms late_one
#print axioms late_two
#print axioms late_three
#print axioms late_three_absent
end CGGap
