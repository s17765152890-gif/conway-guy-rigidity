import GapDoubleValues
namespace CGGap
open BohmanWindow ConwayGuy JungPersistence

def firstValues (m : Nat) := (collisionPairs m).map (fun p => p.1.sum)

theorem first_values_nd {m : Nat} (hm : 1≤m) : (firstValues m).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (pairs_nd hm)
  rintro ⟨A,B⟩ ⟨C,D⟩ e f ne eq
  change A.sum=C.sum at eq
  obtain ⟨⟨a,b,ab,s⟩,y,z⟩ := (pairs_iff hm).mp e
  obtain ⟨⟨c,d,cd,t⟩,y',z'⟩ := (pairs_iff hm).mp f
  have kn := Nat.le_of_lt (bias_thresholds_ordered hm).1
  have ac := no_triple hm kn a b c s eq
  have bd := no_triple hm kn b a d s.symm (s.symm.trans (eq.trans t))
  have bc : B≠C := by intro e; rw [e] at z; exact z y'
  have ad : A≠D := by intro e; rw [e] at y; exact z' y
  exact ne (Prod.ext ((ac.resolve_left ab).resolve_right bc)
    ((bd.resolve_left (Ne.symm ab)).resolve_right ad))

theorem first_values_iff {m x : Nat} (hm : 1≤m) :
    x∈firstValues m ↔ x∈doubleValues m (N m) := by
  let n := N m
  let y := JungEntry.y n m
  let u := cgU n-JungEntry.delta m
  let l := u::core n n
  have kn := Nat.le_of_lt (bias_thresholds_ordered hm).1
  have out : y∉l := (List.nodup_cons.mp (replacement_nodup hm kn)).1
  rw [firstValues,List.mem_map,doubleValues,List.mem_filter,List.contains_iff_mem]
  change (∃ p, p∈collisionPairs m ∧ p.1.sum=x) ↔ x∈sums l ∧ x∈(sums l).map (fun k => k+y)
  constructor
  · rintro ⟨⟨A,B⟩,p,e⟩
    change A.sum=x at e
    obtain ⟨⟨a,b,_,s⟩,h,k⟩ := (pairs_iff hm).mp p
    change A.Sublist (y::l) at a
    change B.Sublist (y::l) at b
    refine ⟨?_,?_⟩
    · rcases List.sublist_cons_iff.mp b with t|⟨B',rfl,_⟩
      · rw [←e,s]; exact sum_occurs t
      exact False.elim (k List.mem_cons_self)
    · rcases List.sublist_cons_iff.mp a with t|⟨A',rfl,t⟩
      · exact False.elim (out (t.subset h))
      exact List.mem_map.mpr ⟨A'.sum,sum_occurs t,by rw [←e,List.sum_cons,Nat.add_comm]⟩
  · rintro ⟨s,t⟩
    obtain ⟨B,b,w⟩ := sum_subset s
    obtain ⟨j,h,d⟩ := List.mem_map.mp t
    obtain ⟨U,u',e⟩ := sum_subset h
    have a : (y::U).sum=x := by rw [List.sum_cons,e,Nat.add_comm]; exact d
    have z : y∉B := fun k => out (b.subset k)
    have ne : y::U≠B := by intro e; rw [←e] at z; exact z List.mem_cons_self
    exact ⟨(y::U,B),(pairs_iff hm).mpr ⟨⟨u'.cons₂ y,b.cons y,ne,a.trans w.symm⟩,
      List.mem_cons_self,z⟩,a⟩

theorem first_values_perm {m : Nat} (hm : 1≤m) :
    (firstValues m).Perm (doubleValues m (N m)) := by
  have kn := Nat.le_of_lt (bias_thresholds_ordered hm).1
  apply List.perm_iff_count.mpr
  intro x
  simp only [nd_count (first_values_nd hm),nd_count (values_spec hm kn).1,first_values_iff hm]

theorem number_doubled {m : Nat} (hm : 1≤m) :
    (doubleValues m (N m)).length=expandedCount m := by
  rw [←(first_values_perm hm).length_eq,firstValues,List.length_map,
    collisionPairs,List.length_map,PairCode.corePairs_length]

theorem number_distinct {m : Nat} (hm : 1≤m) :
    (supportValues m (N m)).length=2^(N m)-expandedCount m := by
  have a := entry_floor hm
  have k := (bias_thresholds_ordered hm).1
  have h := values_total (m:=m) (by omega : 3≤N m)
  rw [number_doubled hm] at h; omega

theorem support_closed {m : Nat} (hm : 2≤m) :
    ((supportValues m (N m)).length:Int)=(2:Int)^(N m)-(2:Int)^(T m-3)*
      (4*reflCount (m-2) 1+5*reflCount (m-2) 2) := by
  have a := entry_floor (by omega : 1≤m)
  have k := (bias_thresholds_ordered (by omega : 1≤m)).1
  have h := values_total (m:=m) (by omega : 3≤N m)
  rw [number_doubled (by omega)] at h
  have eq := congrArg (fun n : Nat => (n:Int)) h
  simp only [Int.natCast_add,Int.natCast_pow] at eq
  rw [←expanded_closed hm]
  change ((supportValues m (N m)).length:Int)+expandedCount m=(2:Int)^(N m) at eq
  omega

#print axioms first_values_nd
#print axioms first_values_iff
#print axioms first_values_perm
#print axioms number_doubled
#print axioms number_distinct
#print axioms support_closed
end CGGap
