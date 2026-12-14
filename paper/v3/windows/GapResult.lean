import GapSet

namespace CGGap
open ConwayGuy JungPersistence

/-- The requirements on a set, written with exactly the same list conventions
as FixedTotal.Jung13.regression. -/
structure Below (n : Nat) (l : List Nat) : Prop where
  unique : l.Nodup
  positive : ∀ a∈l, 0<a
  size : l.length=n
  shared : ((cgTailAux n n).filter l.contains).length=n-2
  height : ∃ h, l.max?=some h ∧ h<JungEntry.benchmark n
  distinct : (sums l).Nodup

theorem below_of_valid {m n : Nat} (hn : 3≤n) (g : Valid m n) :
    Below n (replacement m n) := by
  obtain ⟨hm,he,_⟩ := (valid_window m n hn).mp g
  obtain ⟨nd,pos⟩ := row_of_sums g.2.2
  refine ⟨nd,pos,?_,?_,⟨_,row_max hm he,g.2.1⟩,g.2.2⟩
  · rw [replacement,List.length_cons,List.length_cons,core_length hn]; omega
  · rw [common_core hm he,core_length hn]

theorem below_iff {m n : Nat} (hm : 1≤m) (hn : 3≤n) :
    Below n (replacement m n) ↔ JungEntry.K m+3≤n ∧ n<N m := by
  constructor
  · intro h
    obtain ⟨y,a,b⟩ := h.height
    have le := (List.max?_eq_some_iff Nat.le_refl (fun a b => by omega)
      (fun a b c => by omega)).mp a
    have := le.2 (JungEntry.y n m) List.mem_cons_self
    exact (valid_iff_all hm hn).mp ⟨by omega,h.distinct⟩
  · intro good
    exact below_of_valid hn ⟨hm,(valid_iff_all hm hn).mpr good⟩

/-- In every dimension n >= 13, the original seed admits a two-entry
replacement with the same pair sum, distinct subset sums and lower height
than the benchmark. It keeps exactly the core obtained by erasing u[n]-2
and u[n]. The positivity, size and overlap assertions are in Below. -/
theorem all_dimensions {n : Nat} (hn : 13≤n) :
    ∃ m, 1≤m ∧ Below n (replacement m n) ∧
      (replacement m n).max?=some (JungEntry.y n m) ∧
      JungEntry.y n m<JungEntry.benchmark n ∧
      (cgTailAux n n).filter (replacement m n).contains =
        ((cgTailAux n n).erase (cgU n-2)).erase (cgU n) ∧
      cgU n-JungEntry.delta m+JungEntry.y n m=cgU n+(cgU n-2) := by
  obtain ⟨m,h⟩ := cover hn
  obtain ⟨hm,he,_⟩ := (valid_window m n (by omega)).mp h
  refine ⟨m,hm,below_of_valid (by omega) h,row_max hm he,h.2.1,?_,(offset_order hm he).2.2.2⟩
  rw [core_delete (by omega) (Nat.le_refl _),common_core hm he]

theorem first_gap_all {m n : Nat} (hm : 1≤m) (he : Early.E m≤n) :
    FixedTotal.InD (core n n) (gap m n) ↔ N m≤n := by
  by_cases large : 3≤m
  · exact gap_inD_iff large he
  constructor
  · intro hit
    apply Classical.byContradiction; intro e
    exact (small_inputs (show m=1 ∨ m=2 by omega) he (by omega)).2.2 hit
  · intro up
    have val := GapRollback.gap_value he
    have x := offset_order hm he
    obtain ⟨f,hf⟩ := all_starts m hm
    obtain ⟨u,hu⟩ := high hf up
    obtain ⟨a,ha,b,hb,e⟩ := JungPersistence.realize hu n (by omega)
    rw [hu.bias,Int.one_mul,hu.value] at e
    unfold GapRollback.target at val
    unfold gap
    exact ⟨a,ha,b,hb,by omega⟩

/-- The difference y-x alone detects every failure of this offset family
in the height-admissible range. -/
theorem collision_iff_gap {m n : Nat} (hm : 1≤m) (he : Early.E m≤n) :
    ¬(sums (replacement m n)).Nodup ↔ FixedTotal.InD (core n n) (gap m n) := by
  rw [first_collision_all hm he,first_gap_all hm he]

#print axioms below_of_valid
#print axioms below_iff
#print axioms all_dimensions
#print axioms first_gap_all
#print axioms collision_iff_gap
end CGGap
