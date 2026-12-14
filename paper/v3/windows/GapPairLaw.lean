import GapPairEncode
namespace CGGap
open BohmanWindow ConwayGuy JungPersistence
open PairCode

def rejoin (m : Nat) (p : PairCode.Pair) : PairCode.Pair :=
  (JungEntry.y (N m) m::p.1,(cgU (N m)-JungEntry.delta m)::p.2)

def collisionPairs (m : Nat) := (corePairs m).map (rejoin m)

def IsCollision (m : Nat) (A B : List Nat) : Prop :=
  A.Sublist (replacement m (N m)) ∧ B.Sublist (replacement m (N m)) ∧
    A≠B ∧ A.sum=B.sum

theorem pairs_nd {m : Nat} (hm : 1≤m) : (collisionPairs m).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ (corePairs_nd hm)
  intro u v ne e
  have h : rejoin m u=rejoin m v := e
  simp only [rejoin,Prod.mk.injEq,List.cons.injEq,true_and] at h
  exact ne (Prod.ext h.1 h.2)

theorem pairs_iff {m : Nat} {A B : List Nat} (hm : 1≤m) :
    (A,B)∈collisionPairs m ↔ IsCollision m A B ∧
      JungEntry.y (N m) m∈A ∧ JungEntry.y (N m) m∉B := by
  let n := N m
  let y := JungEntry.y n m
  let x := cgU n-JungEntry.delta m
  have kn := Nat.le_of_lt (bias_thresholds_ordered hm).1
  have gap := gap_value_full hm kn
  have gt : y≠x := by unfold x y n; omega
  have ny : y∉x::core n n := (List.nodup_cons.mp (replacement_nodup hm kn)).1
  constructor
  · intro h
    obtain ⟨⟨U,V⟩,p,k⟩ := List.mem_map.mp h
    obtain ⟨⟨u,v⟩,d⟩ := (corePairs_iff hm).mp p
    change (U.sum:Int)-V.sum= -GapRollback.target m at d
    change (y::U,x::V)=(A,B) at k
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
    have ne : y::U≠x::V := fun e => gt (List.cons.inj e).1
    refine ⟨⟨(u.cons x).cons₂ y,(v.cons₂ x).cons y,ne,?_⟩,List.mem_cons_self,?_⟩
    · rw [List.sum_cons,List.sum_cons]; unfold y x n; omega
    exact fun mem => ny ((v.cons₂ x).subset mem)
  · rintro ⟨⟨a,b,ne,w⟩,_,out⟩
    rcases collision_cases hm kn a b ne w with ⟨U,V,u,v,rfl,rfl⟩|⟨U,V,u,v,rfl,rfl⟩
    · refine List.mem_map.mpr ⟨(U,V),(corePairs_iff hm).mpr ⟨⟨u,v⟩,?_⟩,rfl⟩
      change (U.sum:Int)-V.sum= -GapRollback.target m
      rw [List.sum_cons,List.sum_cons] at w; omega
    exact False.elim (out List.mem_cons_self)

theorem pairs_orientation {m : Nat} {A B : List Nat} (hm : 1≤m) :
    (IsCollision m A B ↔ (A,B)∈collisionPairs m ∨ (B,A)∈collisionPairs m) ∧
      ¬((A,B)∈collisionPairs m ∧ (B,A)∈collisionPairs m) := by
  rw [pairs_iff hm,pairs_iff hm]
  refine ⟨⟨?_,?_⟩,fun h => h.1.2.2 h.2.2.1⟩
  · rintro ⟨a,b,e,s⟩
    have kn := Nat.le_of_lt (bias_thresholds_ordered hm).1
    have ny := (List.nodup_cons.mp (replacement_nodup hm kn)).1
    rcases collision_cases hm kn a b e s with ⟨U,V,u,v,rfl,rfl⟩|⟨U,V,u,v,rfl,rfl⟩
    · exact Or.inl ⟨⟨a,b,e,s⟩,List.mem_cons_self,fun h => ny ((v.cons₂ _).subset h)⟩
    exact Or.inr ⟨⟨b,a,Ne.symm e,s.symm⟩,List.mem_cons_self,fun h => ny ((v.cons₂ _).subset h)⟩
  · rintro (⟨h,_⟩|⟨⟨b,a,e,s⟩,_⟩)
    · exact h
    exact ⟨a,b,Ne.symm e,s.symm⟩

theorem pairs_first : (collisionPairs 1).length=2 := by
  rw [collisionPairs,List.length_map,corePairs_length,expanded_first]

/-- Each unordered pair of distinct equisum subsets occurs just once.
The factor of 2 per shared slot has already been included. -/
theorem pair_count {m : Nat} (hm : 2≤m) :
    ((collisionPairs m).length:Int)=(2:Int)^(T m-3)*
      (4*reflCount (m-2) 1+5*reflCount (m-2) 2) := by
  rw [collisionPairs,List.length_map,corePairs_length,expanded_closed hm]

#print axioms pairs_nd
#print axioms pairs_iff
#print axioms pairs_orientation
#print axioms pairs_first
#print axioms pair_count
end CGGap
