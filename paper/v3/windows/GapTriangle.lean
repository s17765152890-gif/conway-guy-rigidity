import GapFinal
namespace CGGap
open BohmanWindow ConwayGuy DigitTransfer

/-- Sum of u[T(h)] over h=0..k. The first term u[0] vanishes. -/
def triangleMass : Nat → Int
  | 0 => 0
  | k+1 => triangleMass k + cgU (T (k+1))

def E (j : Nat) : Int := (mass cgU j:Int) - cgU j

theorem tri_step (k : Nat) : T (k+1)=T k+k+1 := by
  have h := start_succ (by omega : 1≤k+1)
  rw [start_formula (by omega),start_formula (by omega),Nat.add_sub_cancel,Nat.add_sub_cancel] at h
  omega

theorem tri_mono {i j : Nat} (h : i≤j) : T i≤T j := by
  induction h with
  | refl => omega
  | @step j _ ih => rw [tri_step]; omega

theorem guide_block (k l : Nat) (hl : l≤k+1) :
    cgP (T (k+1)+2+l)=T k+l := by
  let j := T (k+1)+2+l
  have a := tri_step k
  have bt : b j=k+2 := (triangular_block (by omega)).mpr (by
    rw [show k+2-1=k+1 by omega,show k+2=k+1+1 by omega,tri_step (k+1)]
    unfold j; omega)
  simp only [b,if_neg (show ¬j<2 by dsimp [j]; omega)] at bt
  change j-cgR j=T k+l
  unfold j at *
  omega

theorem full_inc (n : Nat) (hn : 1≤n) :
    P (n+1)-(cgU (n+1):Int) = P n - cgU n + cgU (cgP (n+1)) := by
  have u := cgU_rec_add (by omega : 2≤n+1)
  rw [Nat.add_sub_cancel] at u
  rw [P]; omega

theorem block_sum (k l : Nat) (hl : l≤k+2)
    (base : P (T (k+1)+1)-(cgU (T (k+1)+1):Int)=P (T k)+triangleMass k-1) :
    P (T (k+1)+1+l)-(cgU (T (k+1)+1+l):Int)=P (T k+l)+triangleMass k-1 := by
  induction l with
  | zero => exact base
  | succ l ih =>
    have step := full_inc (T (k+1)+1+l) (by omega)
    rw [show T (k+1)+1+l+1=T (k+1)+2+l by omega,guide_block k l (by omega)] at step
    have prev := ih (by omega)
    rw [show T (k+1)+1+l.succ=T (k+1)+2+l by omega,
        show T k+l.succ=T k+l+1 by omega,P.eq_2 (T k+l)]
    omega

theorem tri_base (k : Nat) :
    P (T (k+1)+1)-(cgU (T (k+1)+1):Int)=P (T k)+triangleMass k-1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h := block_sum k (k+2) (by omega) ih
    have a := tri_step k
    have b := tri_step (k+1)
    rw [show T (k+1)+1+(k+2)=T (k+1+1)+1 by omega,
        show T k+(k+2)=T (k+1)+1 by omega,P.eq_2 (T (k+1))] at h
    change P (T (k+1+1)+1)-(cgU (T (k+1+1)+1):Int)=P (T (k+1))+triangleMass (k+1)-1
    rw [triangleMass]; omega

theorem block_identity {k l : Nat} (hk : 2≤k) (hl : l≤k+1) :
    E (T (k+1)+2+l) = E (T k+l+1) + cgU (T k+l+1) + triangleMass k - 1 := by
  have p := block_sum k (l+1) (by omega) (tri_base k)
  have h := tri_mono hk
  have h2 : T 2=3 := by decide
  have a := tri_step k
  rw [show T (k+1)+1+(l+1)=T (k+1)+2+l by omega,
      show T k+(l+1)=T k+l+1 by omega] at p
  have m := mass_full (by omega : 3≤T (k+1)+2+l)
  have n := mass_full (by omega : 3≤T k+l+1)
  unfold E; omega

/-- r=k+2, i=T(k)+l, c=i+r-3. No arithmetic hypotheses on the triangle sum. -/
theorem block_gap {k l q t : Nat} {s : Int} (hk : 2≤k) (hl : l≤k+1)
    (hs : s=1 ∨ s= -1)
    (hw : (q:Int)=E (T k+l+1)+triangleMass k-1-50*s)
    (hb : Band ((t:Int)-((T k:Int)+l+k-1))) :
    ¬Rep cgU (T k+l) q t := by
  have a := tri_step k
  have h := tri_mono hk
  have h2 : T 2=3 := by decide
  have x := block_identity hk hl
  apply five_count_gap (by omega) (by omega : T k+l+2≤T (k+1)+2+l) hs
  · unfold E at *; omega
  · rwa [show ((T (k+1)+2+l:Nat):Int)-4=(T k:Int)+l+k-1 by omega]

theorem C_untrimmed {H K : Nat} (h : 8≤H) :
    ¬Rep cgU K (mass cgU H-50) (H-4) := by
  intro z
  apply C_absent h
  by_cases eq : K≤H+1
  · exact pad z eq
  · apply trim (by omega : H+1≤K) _ z
    intro j hj
    have m := margin h
    have p := mass_full (by omega : 3≤H)
    have u := cgU_mono hj
    omega

#print axioms block_identity
#print axioms block_gap
#print axioms C_untrimmed
end CGGap
