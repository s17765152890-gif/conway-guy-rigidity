import GapOpenTest
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy JungPersistence

def openQ (n : Nat) (v : Vec) := retained n-dot n v+v n*(cgU n:Int)
def openD (n : Nat) (v : Vec) := (n:Int)-4+v n

theorem open_step {i : Nat} (hi : 3≤i) (v : Vec) :
    openQ (i+1) v=openQ i v+(1-(v i-v (i+1)))*(cgU i:Int) ∧
    openD (i+1) v=openD i v+1-(v i-v (i+1)) := by
  unfold openQ openD
  rw [retained_succ hi,dot_step,d,Nat.add_sub_cancel,Int.mul_sub,Int.sub_mul,
    Int.one_mul,Int.sub_mul]
  unfold weight; omega

theorem open_bounds {n : Nat} {v : Vec} (hn : 3≤n) (pin : v 2=v 3) (bias : v 1=2)
    (up : ∀ i, 1≤i → i<n → v i-v (i+1)≤1) :
    0≤openD n v ∧ 0≤openQ n v ∧ openQ n v≤openD n v*(cgU (n-1):Int) := by
  induction hn with
  | refl =>
    have t := up 1 (by decide) (by decide)
    change v 1-v 2≤1 at t
    have eq : dot 3 v=v 1+v 2+2*v 3 := by
      rw [dot_step,dot_step,dot_step]
      change 0+v 1*1+v 2*1+v 3*2=_
      omega
    unfold openQ openD
    rw [eq,show retained 3=1 by decide,show cgU 3=4 by decide,show cgU (3-1)=2 by decide]
    omega
  | @step i hi ih =>
    change 3≤i at hi
    obtain ⟨x,y,z⟩ := ih (fun j l u => up j l (by omega))
    have a := open_step hi v
    have le := Int.mul_le_mul_of_nonneg_left
      (show (cgU (i-1):Int)≤cgU i from Int.ofNat_le.mpr (cgU_mono (by omega))) x
    change ∀ j, 1≤j → j<i+1 → v j-v (j+1)≤1 at up
    have p := up i (by omega) (Nat.lt_succ_self _)
    have h := Int.mul_nonneg (show 0≤1-(v i-v (i+1)) by omega) (Int.ofNat_nonneg (cgU i))
    have e : openD (i+1) v=openD i v+(1-(v i-v (i+1))) := by omega
    change 0≤openD (i+1) v ∧ 0≤openQ (i+1) v ∧ openQ (i+1) v≤openD (i+1) v*(cgU i:Int)
    rw [e,Int.add_mul]
    omega

theorem open_end {n : Nat} {v : Vec} (hn : 15≤n) (pin : v 2=v 3) (bias : v 1=2)
    (s : dot n v=50) (up : ∀ i, 1≤i → i<n → v i-v (i+1)≤1) :
    -1≤v n ∧ v n≤2*(n:Int) := by
  obtain ⟨_,h,w⟩ := open_bounds (by omega : 3≤n) pin bias up
  unfold openQ openD at *
  have tot := mass_full (by omega : 3≤n)
  have pool := pool_bound (by omega : 8≤n)
  change retained n+2=P n at tot
  constructor
  · apply Classical.byContradiction; intro no
    have := Int.mul_le_mul_of_nonneg_right (show v n≤ -2 by omega) (Int.ofNat_nonneg (cgU n))
    omega
  · apply Classical.byContradiction; intro no
    have grow := five_growth (by omega : 8≤n-1)
    rw [Nat.sub_add_cancel (by omega : 1≤n)] at grow
    have a := Int.mul_le_mul_of_nonneg_left (show 9*(cgU (n-1):Int)≤5*cgU n by omega)
      (show 0≤v n by omega)
    have b := Int.mul_le_mul_of_nonneg_right
      (show 5*((n:Int)-4+v n)≤9*v n-1 by omega) (Int.ofNat_nonneg (cgU (n-1)))
    have c := cgU_mono (show 10≤n-1 by omega)
    rw [show cgU 10=309 by decide] at c
    rw [←Int.mul_assoc,Int.mul_comm (v n) 9,Int.mul_assoc,←Int.mul_assoc (v n) 5,
        Int.mul_comm (v n) 5,Int.mul_assoc 5] at a
    rw [Int.mul_assoc 5,Int.sub_mul,Int.mul_assoc 9,Int.one_mul] at b
    have : 0≤retained n := Int.ofNat_nonneg _
    omega

#print axioms open_step
#print axioms open_bounds
#print axioms open_end
end CGGap
