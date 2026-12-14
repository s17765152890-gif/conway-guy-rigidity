import GapWedgeAll
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy JungPersistence

def forkPath (z : Nat) (f : Sign) (i : Nat) : Int :=
  prefixPath f i+2+((i-z:Nat):Int)

theorem fork_step (z : Nat) (f : Sign) (i : Nat) :
    forkPath z f i-forkPath z f (i+1)=f i-(if z≤i then 1 else 0) := by
  have := prefix_step f i
  unfold forkPath; split <;> omega

theorem fork_eval {z n : Nat} (f : Sign) (lz : 3≤z) (le : z≤n) :
    dot n (forkPath z f)=dot n (prefixPath f)+(2+((n-z:Nat):Int))*weight n
      -(retained n-retained z) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases t : n<z
    · have eq : n+1=z := by omega
      subst z
      have e : dot (n+1) (forkPath (n+1) f)=dot (n+1) (raise (prefixPath f) (n+1) 2) := by
        apply total_congr
        intro i l u
        simp [forkPath,raise,u,Nat.sub_eq_zero_of_le u]
      rw [e,raise_dot _ (Nat.le_refl _)]
      simp [weight]
    have prev := ih (by omega)
    have b : (((n+1-z:Nat):Int))=((n-z:Nat):Int)+1 := by omega
    rw [dot_step,dot_step,prev,forkPath,b,retained_succ (by omega : 3≤n),d,Nat.add_sub_cancel]
    simp only [weight,Int.mul_sub,Int.add_mul,Int.one_mul]
    omega

structure ForkData (z n : Nat) (v : Vec) : Prop where
  path : Path z v
  bias : v 1=2
  val : dot n v=50
  last : v n=1
  up : ∀ i, 1≤i → i<n → v i-v (i+1)≤1
  block : ∀ i, z≤i → i<n → -2≤v i-v (i+1) ∧ v i-v (i+1)≤0

theorem fork_data {r z : Nat} {f : Sign} (lz : 3≤z) (le : z≤K r)
    (a : Fork r z f) : ForkData z (K r) (forkPath z f) := by
  obtain ⟨adm,w,c⟩ := a
  have count := CDescent.slot_count (by omega : 3≤K r)
  unfold dc at c
  have t : moment f unitWeight (K r)=((K r-z:Nat):Int)+1 := by omega
  have bias : forkPath z f 1=2 := by
    simp [forkPath,prefixPath,moment,adm.2.1,show 1-z=0 by omega]
  refine ⟨⟨?_,?_,?_⟩,bias,?_,?_,?_,?_⟩
  · rw [bias]; exact ⟨by decide,by decide,1,rfl⟩
  · have e := fork_step z f 2
    rw [if_neg (by omega : ¬z≤2),adm.2.2] at e
    change forkPath z f 2-forkPath z f 3=0-0 at e; omega
  · intro i l u
    rw [fork_step,if_neg (by omega : ¬z≤i),Int.sub_zero]; exact adm.1 i (by omega)
  · rw [fork_eval f lz le,prefix_eval,t,Int.add_mul,Int.add_mul,Int.one_mul]
    unfold dw at w; omega
  · unfold forkPath prefixPath; rw [t]; omega
  · intro i l u
    have := adm.1 i u
    rw [fork_step]; split <;> omega
  · intro i l u
    have := adm.1 i u
    rw [fork_step,if_pos l]; omega

#print axioms fork_step
#print axioms fork_eval
#print axioms fork_data
end CGGap
