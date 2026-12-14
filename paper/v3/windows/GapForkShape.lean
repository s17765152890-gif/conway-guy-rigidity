import GapForkPath
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy JungPersistence

/-- The last -1 is the pivot b. A half-open interval may be empty. -/
structure ForkTail (r z b : Nat) (f : Sign) : Prop where
  left : H r<z
  mid : z≤b
  right : b<K r
  head : f (H r)=1
  gap : ∀ i, H r<i → i<z → f i=0
  ones : ∀ i, z≤i → i<b → f i=1
  pivot : f b= -1
  suffix : ∀ i, b<i → i<K r → f i=0

theorem fork_shape {r z : Nat} {f : Sign} (hr : 6≤r) (hz : H r≤z) (zk : z≤K r)
    (src : Fork r z f) : ∃ b, ForkTail r z b f := by
  obtain ⟨ha,_,kg,_,_⟩ := boundaries hr
  have size := (sizes (by omega : 5≤r)).2.1
  let v := forkPath z f
  have row : ForkData z (K r) v := fork_data (by omega) zk src
  have goal : Anchor (dot (K r) v) (v 1) := by
    rw [row.bias,row.val]; exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨b,zb,bk,gb,drop,neg,pos⟩ := open_break row.path row.up
    (by omega) (by omega) goal (by omega) (by rw [row.last]; decide)
  obtain ⟨wt,flat⟩ := flat_front (by omega) zb bk (by omega) row.path row.bias row.val row.up
    (fun i l h => (row.block i l (by omega)).2) neg pos
  have after := wedge_of_rest hr hz zb (by omega) bk (by omega) row.path row.bias wt pos
  obtain ⟨t,u⟩ := triangle_front hr (by omega : H r≤b) (by omega)
  have gz := mono (show z≤b+1 by omega)
  obtain ⟨p,q⟩ := wedge_law hr t u hz zk (by omega) after
  have lo : H r<z := by
    by_cases e : H r=z
    · rw [e,flat z (by omega) zb] at p; omega
    omega
  have shift (i : Nat) (l : H r≤i) (u : i<b) :
      rest v (K r) b i-rest v (K r) b (i+1)=f i-(if z≤i then 1 else 0) := by
    rw [(rest_change bk pos u).2.2 (by omega)]
    exact fork_step z f i
  have first := shift (H r) (by omega) (by omega)
  rw [if_neg (by omega : ¬z≤H r),q (H r+1) (by omega) (by omega)] at first
  have hi := (src.1.1 (H r) (by omega)).2
  refine ⟨b,lo,zb,bk,by omega,?_,?_,?_,?_⟩
  · intro i l u
    have e := shift i (by omega) (by omega)
    rw [if_neg (by omega : ¬z≤i),q i l (by omega),q (i+1) (by omega) (by omega)] at e
    omega
  · intro i l u
    have e := shift i (by omega) u
    rw [if_pos l,flat i l (by omega),flat (i+1) (by omega) (by omega)] at e
    omega
  · have a := fork_step z f b
    rw [if_pos zb] at a
    have lim := (src.1.1 b bk).1
    change v b-v (b+1)=_ at a; omega
  · intro i l u
    have bound := (row.block b zb bk).1
    have e := rho_tail_step v bk gb
    have t := pos (b+1) (by omega) (by omega)
    have same : ∀ j, b<j → j≤K r → rho v (K r) j=1 := by
      intro j lj uj
      induction lj with
      | refl => change rho v (K r) (b+1)=1; omega
      | @step j lj ih =>
        change b+1≤j at lj
        change j+1≤K r at uj
        have x := ih (by omega)
        have y := rho_tail_step v (by omega : j<K r) (by omega)
        have pj := pos (j+1) (by omega) uj
        have t := (row.block j (by omega) (by omega)).1
        change rho v (K r) (j+1)=1
        omega
    have d := tail_minus gb same i l u
    have x := fork_step z f i
    rw [if_pos (by omega : z≤i)] at x
    change v i-v (i+1)=_ at x
    omega

#print axioms fork_shape
end CGGap
