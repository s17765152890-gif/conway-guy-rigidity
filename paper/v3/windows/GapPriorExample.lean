import GapCardLaw
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

/-- Counterexample to removing the linked-step hypothesis from Stair. -/
def unlinked (i : Nat) : Int :=
  ([0,-2,-3,-3,-4,-3,-2,-3,-2,-1,-2,-3,-2,-1,-2,-2,0,-1,1,0,0,0] : List Int).getD i 0

theorem prior_needed :
    Path 15 unlinked ∧ unlinked 21=0 ∧ dot 21 unlinked= -26 ∧ unlinked 1= -2 ∧
    (∀ i, 1≤i → i<21 → unlinked i-unlinked (i+1)≤1) ∧
    (∀ i, 15≤i → i<21 → -3≤unlinked i-unlinked (i+1)) ∧
    (∀ i, 15<i → i<21 → -2≤unlinked i-unlinked (i+1)) ∧ ¬Stair 15 21 unlinked := by
  have check : ∀ i : Fin 21,
      (1≤i.val → i.val<15 → -1≤unlinked i.val-unlinked (i.val+1)) ∧
      (1≤i.val → unlinked i.val-unlinked (i.val+1)≤1) ∧
      (15≤i.val → -3≤unlinked i.val-unlinked (i.val+1)) ∧
      (15<i.val → -2≤unlinked i.val-unlinked (i.val+1)) := by decide +kernel
  refine ⟨⟨⟨by decide,by decide,-1,by decide⟩,by decide,?_⟩,by decide,by decide +kernel,
    by decide,?_,?_,?_,?_⟩
  · intro i l u
    have h := check ⟨i,by omega⟩
    exact ⟨h.1 l u,h.2.1 l⟩
  · exact fun i l u => (check ⟨i,u⟩).2.1 l
  · exact fun i l u => (check ⟨i,u⟩).2.2.1 l
  · exact fun i l u => (check ⟨i,u⟩).2.2.2 l
  · intro p
    have h := (p.prior 17 (by decide) (by decide) (by decide)).2 16 (by decide) (by decide)
    exact (by decide : ¬unlinked 16-unlinked (16+1)≤0) h

#print axioms prior_needed
end CGGap
