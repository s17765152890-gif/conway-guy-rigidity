import GapRootWords
namespace CGGap
open BohmanWindow ConwayGuy JungPersistence

theorem trees_step {r : Nat} (hr : 5≤r+1) (z : Nat) :
    trees (r+1) z=(pivots (r+1) z).flatMap fun b =>
      (trees r (b-(r+1))).map (glue (r+1) z b) := by
  rw [trees,if_neg (by omega)]

theorem cut_range {r z b : Nat} (hr : 5≤r+1) (p : b∈pivots (r+1) z) :
    H r≤b-(r+1) ∧ b-(r+1)<K r := by
  obtain ⟨l,m,h⟩ := pivot_mem.mp p
  have e := tri_step (r-1)
  rw [Nat.sub_add_cancel (by omega : 1≤r)] at e
  change K r=H r+(r-1)+1 at e
  have k := (sizes hr).2.1
  change K r<z at l
  change K (r+1)=K r+(r+1) at k
  omega

theorem tree_sound {r z : Nat} {f : Sign} (hr : 4≤r) (mem : f∈trees r z) :
    Fork r z f := by
  induction hr generalizing z f with
  | refl => exact root_check _ _ mem
  | @step r hr ih =>
    change 4≤r at hr
    rw [trees_step (by omega : 5≤r+1)] at mem
    obtain ⟨b,p,u,x,rfl⟩ := (show ∃ b, b∈pivots (r+1) z ∧ ∃ u, u∈trees r (b-(r+1)) ∧
        glue (r+1) z b u=f by simpa only [List.mem_flatMap,List.mem_map] using mem)
    obtain ⟨l,m,h⟩ := pivot_mem.mp p
    exact fork_glue (by omega : 5≤r+1) l m h (ih x)

def treeWords (r z : Nat) := (trees r z).map (fun u => word u (K r))

theorem tree_complete {r z : Nat} {f : Sign} (hr : 4≤r) (l : H r≤z) (h : z<K r)
    (a : Fork r z f) : word f (K r)∈treeWords r z := by
  induction hr generalizing z with
  | refl => exact tree_bottom (Or.inl rfl) l h a
  | @step r hr ih =>
    change 4≤r at hr
    by_cases e : r=4
    · exact tree_bottom (Or.inr (by omega)) l h a
    obtain ⟨b,t⟩ := fork_shape (by omega : 6≤r+1) l (Nat.le_of_lt h) a
    have p := pivot_mem.mpr ⟨t.left,t.mid,t.right⟩
    have y := cut_range (by omega : 5≤r+1) p
    obtain ⟨u,x,k⟩ := List.mem_map.mp (ih y.1 y.2 ((t.bridge (by omega)).mp a))
    refine List.mem_map.mpr ⟨glue (r+1) z b u,?_,(t.glue_eq k.symm).symm⟩
    rw [trees_step (by omega : 5≤r+1)]
    exact List.mem_flatMap.mpr ⟨b,p,List.mem_map.mpr ⟨u,x,rfl⟩⟩

theorem tree_iff {r z : Nat} {f : Sign} (hr : 4≤r) (l : H r≤z) (h : z<K r) :
    Fork r z f ↔ word f (K r)∈treeWords r z := by
  refine ⟨tree_complete hr l h,?_⟩
  intro m
  obtain ⟨u,x,k⟩ := List.mem_map.mp m
  have t := tri_mono hr
  change 10≤K r at t
  exact (tree_sound hr x).of_word (by omega) k

theorem fork_step_iff {r z : Nat} {f : Sign} (hr : 5≤r) (l : H r≤z) (h : z<K r) :
    Fork r z f ↔ ∃ b, ForkTail r z b f ∧ Fork (r-1) (b-r) f := by
  constructor
  · intro a
    have e := tree_complete (by omega) l h a
    obtain ⟨u,x,k⟩ := List.mem_map.mp e
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
    rw [trees_step hr] at x
    obtain ⟨b,mem,t⟩ := List.mem_flatMap.mp x
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp t
    obtain ⟨s,d,y⟩ := pivot_mem.mp mem
    have tl := (glue_tail w s d y).of_word k
    exact ⟨b,tl,(tl.bridge hr).mp a⟩
  · rintro ⟨b,t,prev⟩
    exact (t.bridge hr).mpr prev

#print axioms trees_step
#print axioms cut_range
#print axioms tree_sound
#print axioms tree_complete
#print axioms tree_iff
#print axioms fork_step_iff
end CGGap
