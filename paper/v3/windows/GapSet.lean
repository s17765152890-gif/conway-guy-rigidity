import GapCover

namespace CGGap
open ConwayGuy JungPersistence

theorem zero_in_sums (l : List Nat) : 0∈sums l := by
  induction l with
  | nil => decide
  | cons _ _ ih => exact Lower.keep ih

theorem singleton_in_sums {a : Nat} {l : List Nat} (mem : a∈l) : a∈sums l := by
  induction l with
  | nil => simp at mem
  | cons b l ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · simpa using (Lower.takeElem (a:=a) (zero_in_sums l))
    · exact Lower.keep (ih h)

theorem row_of_sums {l : List Nat} (nd : (sums l).Nodup) :
    l.Nodup ∧ ∀ a∈l, 0<a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨n,h⟩ := ih (List.pairwise_append.mp nd).1
    refine ⟨List.nodup_cons.mpr ⟨?_,n⟩,?_⟩
    · intro mem
      exact Lower.separated nd (singleton_in_sums mem) (zero_in_sums l) (by omega)
    · intro b mem
      rcases List.mem_cons.mp mem with rfl|e
      · have := Lower.separated nd (zero_in_sums l) (zero_in_sums l)
        omega
      · exact h b e

/-- The seed in its original order, with precisely indices 2 and 0 removed. -/
theorem core_delete {n j : Nat} (hj : 3≤j) (le : j≤n) :
    ((cgTailAux n j).erase (cgU n-2)).erase (cgU n)=core n j := by
  induction hj with
  | refl =>
    have a := cgU_mono (show 3≤n by omega)
    have b : cgU 3=4 := by decide
    have two : cgU 2=2 := by decide
    simp [cgTailAux,core,cgU_zero,cgU_one,two,show cgU n-1≠cgU n by omega]
  | @step j h ih =>
    change 3≤j at h
    have a := cgU_strictMono (show 2<j by omega)
    have b := cgU_mono (show j≤n by omega)
    have two : cgU 2=2 := by decide
    rw [cgTailAux,core,if_neg (by omega : ¬(j=0 ∨ j=2)),
      List.erase_cons_tail (by rw [beq_iff_eq]; omega),
      List.erase_cons_tail (by rw [beq_iff_eq]; omega),ih (by omega)]

theorem core_perm {n j : Nat} (h : 3≤j) :
    (cgTailAux n j).Perm ((cgU n-2)::cgU n::core n j) := by
  induction h with
  | refl =>
    have e : cgU 2=2 := by decide
    simp [cgTailAux,core,e,cgU_zero]
    exact List.Perm.swap _ _ _
  | @step j h ih =>
    change 3≤j at h
    rw [cgTailAux,core,if_neg (by omega : ¬(j=0 ∨ j=2))]
    exact (ih.cons _).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _))

theorem seed_length (n j : Nat) : (cgTailAux n j).length=j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [cgTailAux,List.length_cons,ih]

theorem core_length {n : Nat} (h : 3≤n) : (core n n).length=n-2 := by
  have a := (core_perm (n:=n) h).length_eq
  rw [seed_length,List.length_cons,List.length_cons] at a; omega

theorem core_le {n j x : Nat} (mem : x∈core n j) : x≤cgU n := by
  induction j with
  | zero => simp [core] at mem
  | succ j ih =>
    rw [core] at mem
    split at mem
    · exact ih mem
    rcases List.mem_cons.mp mem with rfl|e
    · omega
    exact ih e

theorem offset_order {m n : Nat} (hm : 1≤m) (he : Early.E m≤n) :
    0<cgU n-JungEntry.delta m ∧ cgU n-JungEntry.delta m<cgU n-2 ∧
    cgU n<JungEntry.y n m ∧
    cgU n-JungEntry.delta m+JungEntry.y n m=cgU n+(cgU n-2) := by
  have := cgU_mono (entry_floor hm)
  have := cgU_mono (show JungEntry.K m≤n by unfold Early.E at he; omega)
  have v : cgU 10=309 := by decide
  unfold JungEntry.y JungEntry.delta; omega

theorem common_core {m n : Nat} (hm : 1≤m) (he : Early.E m≤n) :
    (cgTailAux n n).filter (replacement m n).contains=core n n := by
  have hn : 3≤n := by unfold Early.E at he; omega
  have nd := (row_of_sums (Early.original n hn)).1
  have na := (List.nodup_cons.mp nd).1
  have nb := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
  obtain ⟨_,lt,hi,_⟩ := offset_order hm he
  have a : ¬(replacement m n).contains (cgU n-2)=true := by
    rw [List.contains_iff_mem,replacement,List.mem_cons,List.mem_cons]
    rintro (h|h|h)
    · omega
    · omega
    · exact na (List.mem_cons.mpr (Or.inr h))
  have b : ¬(replacement m n).contains (cgU n)=true := by
    rw [List.contains_iff_mem,replacement,List.mem_cons,List.mem_cons]
    rintro (h|h|h)
    · omega
    · omega
    · exact nb h
  have keep := (List.filter_eq_self (l:=core n n) (p:=(replacement m n).contains)).mpr
    (fun x h => List.contains_iff_mem.mpr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr h)))))
  have aux (j : Nat) (hj : 3≤j) (le : j≤n) :
      (cgTailAux n j).filter (replacement m n).contains=(core n j).filter (replacement m n).contains := by
    induction hj with
    | refl =>
      have two : cgU 2=2 := by decide
      simp only [cgTailAux,two,cgU_zero,Nat.sub_zero,List.filter_cons_of_neg a]
      have out : cgU n ∉ replacement m n := fun e => b (List.contains_iff_mem.mpr e)
      simp [core,List.filter_cons,out]
    | @step j h ih =>
      change 3≤j at h
      rw [cgTailAux,core,if_neg (by omega : ¬(j=0 ∨ j=2)),List.filter_cons,List.filter_cons,
        ih (by omega)]
  exact (aux n hn (Nat.le_refl _)).trans keep

theorem row_max {m n : Nat} (hm : 1≤m) (he : Early.E m≤n) :
    (replacement m n).max?=some (JungEntry.y n m) := by
  apply (List.max?_eq_some_iff Nat.le_refl (fun a b => by omega)
    (fun a b c => by omega)).mpr
  refine ⟨List.mem_cons_self,?_⟩
  have hi := (offset_order hm he).2.2.1
  intro x h
  rw [replacement,List.mem_cons,List.mem_cons] at h
  rcases h with rfl|rfl|c
  · omega
  · omega
  · have := core_le c; omega

#print axioms row_of_sums
#print axioms core_delete
#print axioms core_perm
#print axioms core_length
#print axioms offset_order
#print axioms common_core
#print axioms row_max
end CGGap
