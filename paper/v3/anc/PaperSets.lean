import RoundedGuide

namespace BohmanAudit.Paper
open ConwayGuy

#check @BohmanAudit.theorem1
#check @BohmanAudit.row_indices
#check @BohmanAudit.nearest_guide_iff

def row (n : Nat) : (Nat → Prop) := fun a => ∃ j<n, a=cgU n-cgU j

theorem mem_aux (n k a : Nat) :
    a∈cgTailAux n k ↔ ∃ j<k, a=cgU n-cgU j := by
  induction k with
  | zero => simp [cgTailAux]
  | succ k ih =>
    simp only [cgTailAux,List.mem_cons,ih]
    constructor
    · rintro (e|⟨j,h,e⟩)
      · exact ⟨k,by omega,e⟩
      · exact ⟨j,by omega,e⟩
    · rintro ⟨j,h,e⟩
      by_cases eq : j=k
      · exact Or.inl (eq ▸ e)
      · exact Or.inr ⟨j,by omega,e⟩

theorem row_enum (n : Nat) :
    (cgTailAux n n).Nodup ∧ (cgTailAux n n).length=n ∧
    (∀ a, a∈cgTailAux n n ↔ row n a) ∧ (∀ a, row n a → 0<a) := by
  have aux (k : Nat) (hk : k≤n) : (cgTailAux n k).Nodup ∧ (cgTailAux n k).length=k := by
    induction k with
    | zero => simp [cgTailAux]
    | succ k ih =>
      obtain ⟨nd,len⟩ := ih (by omega)
      refine ⟨List.nodup_cons.mpr ⟨?_,nd⟩,by simp [cgTailAux,len]⟩
      intro h
      obtain ⟨j,hj,e⟩ := (mem_aux _ _ _).mp h
      have := cgU_strictMono hj
      have := cgU_mono (show k≤n by omega)
      omega
  refine ⟨(aux n (by omega)).1,(aux n (by omega)).2,mem_aux n n,?_⟩
  rintro a ⟨j,h,rfl⟩
  have := cgU_strictMono h
  omega

/-- Sum of those row values belonging to X, with each row value enumerated once. -/
noncomputable def selected (L : List Nat) (X : (Nat → Prop)) : Nat := by
  classical
  exact (L.filter (fun a => decide (X a))).sum

private theorem mem_sum (L : List Nat) (X : (Nat → Prop)) : selected L X∈sums L := by
  classical
  induction L with
  | nil => simp [selected,sums]
  | cons a L ih =>
    by_cases h : X a
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨_,ih,by simp [selected,h,Nat.add_comm]⟩
    · apply List.mem_append_left
      simpa [selected,h] using ih

private theorem agree {L : List Nat} {X Y : (Nat → Prop)} (nd : (sums L).Nodup)
    (eq : selected L X=selected L Y) : ∀ a∈L, X a ↔ Y a := by
  classical
  induction L with
  | nil => simp
  | cons a L ih =>
    have parts := List.pairwise_append.mp nd
    have dis := parts.2.2
    have splitHead (head : X a ↔ Y a) (tail : selected L X=selected L Y) :
        ∀ z∈a::L, X z ↔ Y z := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact head
      · exact ih parts.1 tail z hz
    by_cases x : X a <;> by_cases y : Y a
    · apply splitHead (by simp [x,y])
      simpa [selected,x,y] using eq
    · exfalso
      apply dis _ (mem_sum L Y) _ (List.mem_map.mpr ⟨_,mem_sum L X,rfl⟩)
      simpa [selected,x,y,Nat.add_comm] using eq.symm
    · exfalso
      apply dis _ (mem_sum L X) _ (List.mem_map.mpr ⟨_,mem_sum L Y,rfl⟩)
      simpa [selected,x,y,Nat.add_comm] using eq
    · apply splitHead (by simp [x,y])
      simpa [selected,x,y] using eq

theorem subset_sums_distinct (n : Nat) (X Y : (Nat → Prop))
    (hx : ∀ a, X a → row n a) (hy : ∀ a, Y a → row n a) (different : X ≠ Y) :
    selected (cgTailAux n n) X ≠ selected (cgTailAux n n) Y := by
  intro eq
  apply different
  funext a
  apply propext
  by_cases h : row n a
  · exact agree (BohmanAudit.theorem1 n) eq a ((mem_aux n n a).mpr h)
  · exact ⟨fun x => False.elim (h (hx a x)),fun y => False.elim (h (hy a y))⟩

theorem triangular_twin {n : Nat} (hn : 5≤n) (step : cgP n=cgP (n-1)) :
    (sums (cgA0 n :: (cgA1 n-cgA0 n) :: cgTail n)).Nodup :=
  tail_twin_exists hn step (BohmanAudit.full_row (by omega))

#print axioms BohmanAudit.theorem1
#print axioms row_enum
#print axioms subset_sums_distinct
#print axioms triangular_twin
end BohmanAudit.Paper
