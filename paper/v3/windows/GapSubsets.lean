import GapCardLift
namespace CGGap
open ConwayGuy JungPersistence

theorem sum_occurs {A C : List Nat} (a : A.Sublist C) : A.sum∈sums C := by
  induction a with
  | slnil => simp [sums]
  | cons _ _ ih => exact Lower.keep ih
  | cons₂ x _ ih => rw [List.sum_cons,Nat.add_comm]; exact Lower.takeElem ih

theorem subset_inj {C A B : List Nat} (nd : (sums C).Nodup) (a : A.Sublist C)
    (b : B.Sublist C) (e : A.sum=B.sum) : A=B := by
  induction C generalizing A B with
  | nil => simp at a b; rw [a,b]
  | cons x C ih =>
    have sub : (sums C).Nodup := (List.pairwise_append.mp nd).1
    rcases List.sublist_cons_iff.mp a with ha|⟨A,rfl,ha⟩ <;>
      rcases List.sublist_cons_iff.mp b with hb|⟨B,rfl,hb⟩
    · exact ih sub ha hb e
    · rw [List.sum_cons] at e
      exact False.elim (Lower.separated nd (sum_occurs ha) (sum_occurs hb) (by omega))
    · rw [List.sum_cons] at e
      exact False.elim (Lower.separated nd (sum_occurs hb) (sum_occurs ha) (by omega))
    · rw [List.sum_cons,List.sum_cons] at e
      exact congrArg (List.cons x) (ih sub ha hb (by omega))

/-- Record an oriented exchange as two actual sublists. -/
def Swaps (C : List Nat) (x y : Nat) (A B : List Nat) : Prop :=
  ∃ a b, a.Sublist C ∧ b.Sublist C ∧ A=y::a ∧ B=x::b

theorem swap_forced {C A B : List Nat} {x y : Nat}
    (ny : (sums (y::C)).Nodup) (nt : ¬FixedTotal.InD C (x+y))
    (a : A.Sublist (x::C)) (b : B.Sublist (x::C))
    (eq : y+A.sum=B.sum) : Swaps C x y (y::A) B := by
  rcases List.sublist_cons_iff.mp a with ha|⟨A,rfl,ha⟩ <;>
    rcases List.sublist_cons_iff.mp b with hb|⟨B,rfl,hb⟩
  · exact False.elim (Lower.separated ny (sum_occurs hb) (sum_occurs ha) (by omega))
  · exact ⟨A,B,ha,hb,rfl,rfl⟩
  · rw [List.sum_cons] at eq
    exact False.elim (nt ⟨_,sum_occurs hb,_,sum_occurs ha,by omega⟩)
  · rw [List.sum_cons,List.sum_cons] at eq
    exact False.elim (Lower.separated ny (sum_occurs hb) (sum_occurs ha) (by omega))

theorem swap_cases {C A B : List Nat} {x y : Nat}
    (nx : (sums (x::C)).Nodup) (ny : (sums (y::C)).Nodup) (nt : ¬FixedTotal.InD C (x+y))
    (a : A.Sublist (y::x::C)) (b : B.Sublist (y::x::C))
    (ne : A≠B) (eq : A.sum=B.sum) : Swaps C x y A B ∨ Swaps C x y B A := by
  rcases List.sublist_cons_iff.mp a with ha|⟨A,rfl,ha⟩ <;>
    rcases List.sublist_cons_iff.mp b with hb|⟨B,rfl,hb⟩
  · exact False.elim (ne (subset_inj nx ha hb eq))
  · exact Or.inr (swap_forced ny nt hb ha (by rw [List.sum_cons] at eq; omega))
  · exact Or.inl (swap_forced ny nt ha hb (by rw [List.sum_cons] at eq; omega))
  · rw [List.sum_cons,List.sum_cons] at eq
    exact False.elim (ne (congrArg (List.cons y) (subset_inj nx ha hb (by omega))))

theorem replacement_nodup {m n : Nat} (hm : 1≤m) (kn : JungEntry.K m≤n) :
    (replacement m n).Nodup := by
  obtain ⟨sx,sy⟩ := singles_always_distinct hm kn
  have y := gap_value_full hm kn
  have out := (List.nodup_cons.mp (row_of_sums sy).1).1
  refine List.nodup_cons.mpr ⟨?_,(row_of_sums sx).1⟩
  intro e
  rcases List.mem_cons.mp e with e|e
  · omega
  · exact out e

theorem collision_cases {m n : Nat} {A B : List Nat} (hm : 1≤m) (kn : JungEntry.K m≤n)
    (a : A.Sublist (replacement m n)) (b : B.Sublist (replacement m n))
    (ne : A≠B) (eq : A.sum=B.sum) :
    let s := Swaps (core n n) (cgU n-JungEntry.delta m) (JungEntry.y n m)
    s A B ∨ s B A := by
  have h := singles_always_distinct hm kn
  exact swap_cases h.1 h.2 (only_gap hm kn).2.2.1 a b ne eq

#print axioms sum_occurs
#print axioms subset_inj
#print axioms swap_forced
#print axioms swap_cases
#print axioms replacement_nodup
#print axioms collision_cases
end CGGap
