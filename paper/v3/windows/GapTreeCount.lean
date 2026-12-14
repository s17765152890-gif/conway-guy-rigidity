import GapTreeLaw
namespace CGGap
open BohmanWindow ConwayGuy JungPersistence

theorem word_glue_cancel {r z b : Nat} {f g : Sign} (hr : 5≤r)
    (h : word (glue r z b f) (K r)=word (glue r z b g) (K r)) :
    word f (H r)=word g (H r) := by
  have size := (sizes hr).2.1
  apply word_eq.mpr
  intro i l
  have e := word_eq.mp h i (by omega)
  simpa [glue,l] using e

theorem tree_nodup {r : Nat} (hr : 4≤r) (z : Nat) : (treeWords r z).Nodup := by
  induction hr generalizing z with
  | refl =>
    change ((roots z).map (fun f => word f 10)).Nodup
    unfold roots
    split
    · decide +kernel
    split <;> decide +kernel
  | @step r hr ih =>
    change 4≤r at hr
    have le : 5≤r+1 := by omega
    unfold treeWords List.Nodup
    rw [trees_step le,List.map_flatMap,List.pairwise_flatMap]
    constructor
    · intro b h
      rw [List.map_map,List.pairwise_map]
      have t := ih (b-(r+1))
      unfold treeWords List.Nodup at t
      rw [List.pairwise_map] at t
      exact List.Pairwise.imp (fun ne e => ne (word_glue_cancel le e)) t
    · have nd : (pivots (r+1) z).Nodup := List.Pairwise.filter _ List.nodup_range
      apply List.Pairwise.imp_of_mem _ nd
      intro b d hb hd ne x hx y hy eq
      obtain ⟨l,m,k⟩ := pivot_mem.mp hb
      obtain ⟨l',m',k'⟩ := pivot_mem.mp hd
      rw [List.map_map] at hx hy
      obtain ⟨f,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hy
      have a := (glue_tail f l m k).of_word eq
      exact ne (a.unique (glue_tail u l' m' k'))

/-- Exact count of different signed rows. No evaluation of cgU or
enumeration of subset sums occurs in this recurrence. -/
def branchCount : Nat → Nat → Nat
  | 0, _ => 0
  | r+1, z =>
    if r+1=4 then (if z=8 then 1 else if z=9 then 2 else 0)
    else ((pivots (r+1) z).map (fun b => branchCount r (b-(r+1)))).sum

theorem tree_length {r : Nat} (hr : 4≤r) (z : Nat) :
    (treeWords r z).length=branchCount r z := by
  unfold treeWords
  rw [List.length_map]
  induction hr generalizing z with
  | refl =>
    change (roots z).length=(if z=8 then 1 else if z=9 then 2 else 0)
    unfold roots; split
    · rfl
    split <;> rfl
  | @step r hr ih =>
    change 4≤r at hr
    change (trees (r+1) z).length=branchCount (r+1) z
    rw [trees_step (by omega),List.length_flatMap,branchCount,if_neg (by omega)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b _
    simp only [List.length_map,ih]

#print axioms word_glue_cancel
#print axioms tree_nodup
#print axioms tree_length
end CGGap
