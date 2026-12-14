import GapForcedTail
namespace CGGap
open BohmanWindow ConwayGuy DigitTransfer JungPersistence

/-- Weight and ordinary count in the digits 1-f, with 0 and 2 omitted. -/
def dw (f : Sign) (i : Nat) : Int := retained i-moment f weight i
def dc (f : Sign) (i : Nat) : Int := (slots i:Int)-moment f unitWeight i

theorem digits_of {f : Sign} {n : Nat} (a : Early.Admissible n f) :
    Z n (dw f n) (dc f n) := by
  have h := digitize (negate_adm a)
  rw [negate_moment,negate_moment] at h
  exact h.change (by unfold dw; omega) (by unfold dc; omega)

theorem dw_bounds {f : Sign} {n : Nat} (a : Early.Admissible n f) :
    0≤dw f n ∧ dw f n≤2*retained n := by
  obtain ⟨_,_,_,w,_⟩ := digits_of a
  obtain ⟨_,_,_,x,_⟩ := digitize a
  unfold dw at *; omega

theorem dw_inc {i : Nat} (f : Sign) (hi : 3≤i) :
    dw f (i+1)=dw f i+(1-f i)*weight i ∧ dc f (i+1)=dc f i+1-f i := by
  unfold dw dc retained
  rw [mass,slots,if_neg (by omega : ¬(i=0 ∨ i=2)),moment,moment,unitWeight,
      Int.mul_one,Int.sub_mul,Int.one_mul]
  rw [if_neg (by omega : ¬(i=0 ∨ i=2))]
  unfold weight; omega

theorem retained_succ {i : Nat} (hi : 3≤i) : retained (i+1)=retained i+weight i := by
  unfold retained weight
  rw [mass,if_neg (by omega : ¬(i=0 ∨ i=2)),Int.natCast_add]

theorem adm_cut {f : Sign} {a n : Nat} (h : Early.Admissible n f) (le : a≤n) :
    Early.Admissible a f := ⟨fun i hi => h.1 i (by omega),h.2⟩

theorem high_zero {f : Sign} {a n : Nat} (h : Early.Admissible n f) (lo : 3≤a)
    (le : a≤n) (bound : dw f n<weight a) :
    (∀ i, a≤i → i<n → f i=1) ∧ dw f n=dw f a ∧ dc f n=dc f a := by
  induction le with
  | refl => exact ⟨fun _ l u => by omega,rfl,rfl⟩
  | @step n le ih =>
    simp only [Nat.succ_eq_add_one] at bound ⊢
    change a≤n at le
    have adv := dw_inc f (show 3≤n by omega)
    have sm := adm_cut h (Nat.le_succ n)
    have low := (dw_bounds sm).1
    have v := h.1 n (by omega)
    have last : f n=1 := by
      by_cases bad : f n<1
      · have := Int.mul_le_mul_of_nonneg_right (by omega : 1≤1-f n)
          (show 0≤weight n from Int.ofNat_nonneg _)
        rw [Int.one_mul] at this
        have m := cgU_mono le
        unfold weight at *; omega
      omega
    rw [last,Int.sub_self,Int.zero_mul] at adv
    obtain ⟨tail,w,t⟩ := ih sm (by omega)
    refine ⟨?_,by omega,by omega⟩
    intro i l u
    by_cases e : i=n
    · rwa [e]
    exact tail i l (by omega)

theorem high_ones {f : Sign} {a n : Nat} (lo : 3≤a) (le : a≤n)
    (tail : ∀ i, a≤i → i<n → f i=1) : dw f n=dw f a ∧ dc f n=dc f a := by
  induction le with
  | refl => exact ⟨rfl,rfl⟩
  | @step n le ih =>
    simp only [Nat.succ_eq_add_one]
    have h := ih (fun i l u => tail i l (by omega))
    have adv := dw_inc f (Nat.le_trans lo le)
    rw [tail n le (by omega),Int.sub_self,Int.zero_mul] at adv
    omega

/-- Remaining target below K after the two leading digits 2,2. -/
def startWeight (r : Nat) := retained (K r)+X r-weight (H r)
def fullWeight (r : Nat) := startWeight r+2*weight (K r)+2*weight (K r+1)

theorem lead_limits {r : Nat} (hr : 5≤r) :
    E (L r+4)-(2*weight (K r)-50)=fullWeight r ∧
    fullWeight r<weight (K r+3) ∧
    fullWeight r<2*weight (K r+2) ∧
    2*retained (K r+1)+weight (K r+1)<fullWeight r ∧
    2*retained (K r)<startWeight r+2*weight (K r) := by
  by_cases small : r=5
  · subst r; decide +kernel
  have hr6 : 6≤r := by omega
  obtain ⟨h,k,l⟩ := sizes hr
  have high := (late_id hr6).2.2.2
  have step := (weights hr).1
  have cap := grow_six (H r)
  have cap' := cgU_mono (show H r+6≤K r by omega)
  have v := tri_double (by omega : 2≤r)
  change weight (K r+1)+weight (H r)=2*weight (K r) at v
  have f := cgU_rec_add (by omega : 2≤K r+2)
  rw [show K r+2-1=K r+1 by omega,(k_guide hr6).2] at f
  have z := cgU_rec_add (by omega : 2≤K r+3)
  have p : cgP (K r+3)=H r+1 := by
    have b := guide_block (r-1) 1 (by omega)
    rw [Nat.sub_add_cancel (by omega : 1≤r)] at b
    exact b
  rw [show K r+3-1=K r+2 by omega,p] at z
  have upper : X r≤P (H r)+49 := by
    have t := tri_less (by omega : 1≤r-2)
    have a := tri_step (r-2)
    rw [show r-2+1=r-1 by omega] at a
    have le : T (r-2)+1≤H r := by unfold H; omega
    have aux {i j : Nat} (ij : i≤j) : P i≤P j := by
      induction ij with
      | refl => omega
      | step _ ih => rw [P]; omega
    unfold X; have := aux le; omega
  have hu := margin (by omega : 8≤H r)
  have u := cgU_rec_add (by omega : 2≤H r+1)
  rw [Nat.add_sub_cancel] at u
  have a := mass_full (by omega : 3≤H r)
  have b := mass_full (by omega : 3≤L r+4)
  have last := retained_succ (by omega : 3≤K r)
  have big := cgU_mono (show 10≤H r by omega)
  have ten : cgU 10=309 := by decide
  unfold deficit Q offset BWeight at high
  rw [prefix_eq] at high
  unfold E fullWeight startWeight
  unfold retained weight at *
  omega

#print axioms digits_of
#print axioms dw_bounds
#print axioms dw_inc
#print axioms high_zero
#print axioms high_ones
#print axioms lead_limits
end CGGap
