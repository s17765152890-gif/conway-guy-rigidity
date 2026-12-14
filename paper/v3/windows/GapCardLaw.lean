import GapSubsets
namespace CGGap
open ConwayGuy JungPersistence

/-- An actual collision, oriented by the larger inserted entry. -/
def SizeGap (m n : Nat) (b : Int) : Prop :=
  ∃ A B : List Nat, A.Sublist (replacement m n) ∧ B.Sublist (replacement m n) ∧
    A≠B ∧ A.sum=B.sum ∧ JungEntry.y n m∈A ∧ (A.length:Int)-B.length=b

theorem oriented_gap {m n : Nat} (hm : 1≤m) (kn : JungEntry.K m≤n) (b : Int) :
    SizeGap m n b ↔ GapAt m n b := by
  rw [gap_subsets hm kn]
  constructor
  · rintro ⟨A,B,a,d,ne,eq,y,card⟩
    rcases collision_cases hm kn a d ne eq with ⟨U,V,h,k,rfl,rfl⟩|⟨U,V,h,k,rfl,rfl⟩
    · refine ⟨U,V,h,k,by simpa using eq,?_⟩
      rw [List.length_cons,List.length_cons] at card; omega
    · have out := (List.nodup_cons.mp (replacement_nodup hm kn)).1
      exact False.elim (out ((k.cons₂ _).subset y))
  · rintro ⟨A,B,a,d,eq,card⟩
    let x := cgU n-JungEntry.delta m
    let y := JungEntry.y n m
    have ne : y≠x := by
      have h := gap_value_full hm kn; unfold x y; omega
    refine ⟨y::A,x::B,(a.cons x).cons₂ y,(d.cons₂ x).cons y,
      fun h => ne (List.cons.inj h).1,?_,List.mem_cons_self,?_⟩
    · rw [List.sum_cons,List.sum_cons]; exact eq
    · rw [List.length_cons,List.length_cons]; omega

/-- First dimension for each signed size difference of the two subsets.
No assumption about how either subset was constructed is made. -/
theorem size_spectrum {m n : Nat} (hm : 1≤m) (kn : JungEntry.K m≤n) (b : Int) :
    SizeGap m n b ↔
    (b=1 ∧ N m≤n) ∨ (b=0 ∧ N m+1≤n) ∨ (b= -1 ∧ opposite m≤n) := by
  rw [oriented_gap hm kn,bias_spectrum hm kn]

theorem same_size_iff {m n : Nat} (hm : 1≤m) (kn : JungEntry.K m≤n) :
    (∃ A B : List Nat, A.Sublist (replacement m n) ∧ B.Sublist (replacement m n) ∧
      A≠B ∧ A.sum=B.sum ∧ A.length=B.length) ↔ N m+1≤n := by
  have e : SizeGap m n 0 ↔ N m+1≤n := by rw [size_spectrum hm kn]; omega
  rw [←e]
  constructor
  · rintro ⟨A,B,a,d,ne,eq,c⟩
    rcases collision_cases hm kn a d ne eq with ⟨U,V,h,k,rfl,rfl⟩|⟨U,V,h,k,rfl,rfl⟩
    · exact ⟨_,_,a,d,ne,eq,List.mem_cons_self,by omega⟩
    · exact ⟨_,_,d,a,Ne.symm ne,eq.symm,List.mem_cons_self,by omega⟩
  · rintro ⟨A,B,a,d,ne,eq,_,c⟩
    exact ⟨A,B,a,d,ne,eq,by omega⟩

theorem adjacent_sizes {m n : Nat} {A B : List Nat} (hm : 1≤m) (kn : JungEntry.K m≤n)
    (a : A.Sublist (replacement m n)) (b : B.Sublist (replacement m n))
    (eq : A.sum=B.sum) : A.length≤B.length+1 ∧ B.length≤A.length+1 := by
  by_cases ne : A=B
  · subst B; omega
  rcases collision_cases hm kn a b ne eq with ⟨U,V,h,k,rfl,rfl⟩|⟨U,V,h,k,rfl,rfl⟩
  · have := (size_spectrum hm kn _).mp ⟨_,_,a,b,ne,eq,List.mem_cons_self,rfl⟩; omega
  · have := (size_spectrum hm kn _).mp ⟨_,_,b,a,Ne.symm ne,eq.symm,List.mem_cons_self,rfl⟩; omega

theorem no_triple {m n : Nat} {A B C : List Nat} (hm : 1≤m) (kn : JungEntry.K m≤n)
    (a : A.Sublist (replacement m n)) (b : B.Sublist (replacement m n))
    (c : C.Sublist (replacement m n)) (ab : A.sum=B.sum) (ac : A.sum=C.sum) :
    A=B ∨ A=C ∨ B=C := by
  have nx := (singles_always_distinct hm kn).1
  by_cases ne : A=B
  · exact Or.inl ne
  by_cases ne' : A=C
  · exact Or.inr (Or.inl ne')
  right; right
  have out := (List.nodup_cons.mp (replacement_nodup hm kn)).1
  have q := collision_cases hm kn a c ne' ac
  rcases collision_cases hm kn a b ne ab with ⟨U,V,h,k,rfl,rfl⟩|⟨U,V,h,k,rfl,rfl⟩
  · rcases q with ⟨U',V',h',k',p,rfl⟩|⟨U',V',h',k',p,e⟩
    · exact subset_inj nx (k.cons₂ _) (k'.cons₂ _) (ab.symm.trans ac)
    · exact False.elim (out (List.mem_cons.mpr (Or.inl (List.cons.inj e).1)))
  · rcases q with ⟨U',V',h',k',e,p⟩|⟨U',V',h',k',rfl,e⟩
    · exact False.elim (out (List.mem_cons.mpr (Or.inl (List.cons.inj e).1.symm)))
    · rw [List.sum_cons,List.sum_cons] at ab ac
      exact congrArg (List.cons _) (subset_inj nx (h.cons _) (h'.cons _) (by omega))

#print axioms oriented_gap
#print axioms size_spectrum
#print axioms same_size_iff
#print axioms adjacent_sizes
#print axioms no_triple
end CGGap
