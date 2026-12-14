import GapFour
namespace CGGap
open BohmanWindow ConwayGuy DigitTransfer

def offset (r : Nat) := cgU (K r)-24
def deficit (r s : Nat) := Q (L r+s) (offset r)
def Late (r s : Nat) : Prop :=
  Z (L r+s) (deficit r s) ((L r:Int)+s-3)

theorem prefix_eq (n : Nat) : (prefixSum cgU n:Int)=P n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prefixSum,P,Int.natCast_add,ih]

theorem k_guide {r : Nat} (hr : 6≤r) :
    cgP (K r)+1=H r ∧ cgP (K r+2)=H r := by
  have ⟨_,_,gK,_,_⟩ := boundaries hr
  obtain ⟨h,k,l⟩ := sizes (by omega : 5≤r)
  have a := cgR_ge_two (by omega : 2≤K r)
  have b := cgR_le (by omega : 2≤K r)
  have y := guide_block (r-1) 0 (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤r)] at y
  refine ⟨?_,y⟩
  unfold g BohmanWindow.b at gK
  rw [if_neg (by omega : ¬K r<2)] at gK
  unfold cgP; omega

theorem late_id {r : Nat} (hr : 6≤r) :
    deficit r 1=AWeight r ∧ deficit r 2=BWeight r ∧
    deficit r 3=BWeight r+cgU (K r+1) ∧
    deficit r 4=BWeight r+cgU (K r+1)+cgU (K r+2) := by
  obtain ⟨h,k,l⟩ := sizes (by omega : 5≤r)
  obtain ⟨_,wb,w,_⟩ := weights (by omega : 5≤r)
  have init : deficit r 1=AWeight r := by
    have val := triE_next (by omega : 2≤r)
    have z := triE (by omega : 2≤r)
    have x := triangleMass.eq_2 (r-1)
    rw [show (r-1).succ=r by omega,Nat.sub_add_cancel (by omega : 1≤r)] at x
    have y := mass_full (by omega : 3≤L r+1)
    have a : 24≤cgU (K r) := cgU_mono (by omega : 6≤K r)
    unfold deficit Q offset
    rw [prefix_eq]
    change E (L r+1)=P (K r)+triangleMass r-3 at val
    change E (L r)=P (K r)+triangleMass (r-1)-3 at z
    change triangleMass r=triangleMass (r-1)+cgU (K r) at x
    unfold E at z val w; omega
  have step (s : Nat) (hs : s≤2) :
      deficit r (2+s)=deficit r (1+s)+cgU (K r+s) := by
    have y := increment (L r+1+s) (offset r) (by omega)
    have guide : cgP (L r+2+s)=K r+s := guide_block r s (by omega)
    rw [show L r+1+s+1=L r+2+s by omega,guide] at y
    unfold deficit
    rwa [show L r+(2+s)=L r+2+s by omega,show L r+(1+s)=L r+1+s by omega]
  have b := step 0 (by decide)
  have c := step 1 (by decide)
  have d := step 2 (by decide)
  simp only [Nat.reduceAdd,Nat.add_zero] at b c d
  exact ⟨init,by omega,by omega,by omega⟩

theorem grow_six (n : Nat) : 13*(cgU n:Int)≤cgU (n+6) := by
  have one (k : Nat) : (cgU k:Int)+cgU (k+1)≤cgU (k+2) := by
    have a := BohmanElim.mass k
    rw [BohmanElim.d_prefix,BohmanElim.d,show k+2-1=k+1 by omega] at a
    omega
  have z := cgU_mono (Nat.le_succ n)
  have a := one n
  have b := one (n+1)
  have c := one (n+2)
  have d := one (n+3)
  have e := one (n+4)
  simp only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.reduceAdd] at *
  omega

theorem tri_less {k : Nat} (hk : 1≤k) : triangleMass k≤P (T k+1) := by
  have monoP {a b : Nat} (h : a≤b) : P a≤P b := by
    induction h with
    | refl => omega
    | step _ ih => rw [P]; omega
  induction hk with
  | refl => decide
  | @step k hk ih =>
    have a := tri_step k
    have b := monoP (by omega : T k+1≤T (k+1))
    change triangleMass (k+1)≤P (T (k+1)+1)
    rw [triangleMass,P]
    omega

/-- A short growth argument suffices. We only need AWeight<u[K],
not the sharper H+1 cutoff. -/
theorem late_limits {r : Nat} (hr : 6≤r) :
    0≤AWeight r ∧ AWeight r<cgU (K r) ∧ BWeight r<cgU (K r+1) ∧
    BWeight r+cgU (K r+1)<cgU (K r+2) := by
  obtain ⟨h,k,l⟩ := sizes (by omega : 5≤r)
  have ub : X r≤P (H r)+49 := by
    have t := tri_less (by omega : 1≤r-2)
    have a := tri_step (r-2)
    rw [show r-2+1=r-1 by omega] at a
    have le : T (r-2)+1≤H r := by unfold H; omega
    have monoP {i j : Nat} (ij : i≤j) : P i≤P j := by
      induction ij with
      | refl => omega
      | step _ ih => rw [P]; omega
    unfold X
    have := monoP le; omega
  have xp : 49≤X r := by
    have aux (i : Nat) : 0≤triangleMass i := by
      induction i with
      | zero => decide
      | succ i ih => rw [triangleMass]; omega
    unfold X; have := aux (r-2); omega
  have hu := margin (by omega : 8≤H r)
  have a := cgU_rec_add (by omega : 2≤H r+1)
  rw [Nat.add_sub_cancel] at a
  have h0 := mass_full (by omega : 3≤H r)
  have c := grow_six (H r)
  have d := cgU_mono (by omega : H r+6≤K r)
  have e := tri_double (by omega : 2≤r)
  change (cgU (K r+1):Int)+cgU (H r)=2*cgU (K r) at e
  have f := cgU_rec_add (by omega : 2≤K r+2)
  rw [show K r+2-1=K r+1 by omega,(k_guide hr).2] at f
  have wb := (weights (by omega : 5≤r)).2.1
  unfold AWeight retained at *
  omega

#print axioms k_guide
#print axioms late_id
#print axioms grow_six
#print axioms late_limits
end CGGap
