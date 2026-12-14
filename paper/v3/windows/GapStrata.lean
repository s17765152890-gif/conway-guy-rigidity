import GapProfiles
namespace CGGap
open BohmanWindow ConwayGuy JungPersistence PairCode

def strata (m k b : Nat) := (collisionPairs m).filter fun p =>
  decide (shared p=k ∧ p.1.length=b+k+1 ∧ p.2.length=b+k)

theorem tally_select {α : Type} (p : α → Prop) [DecidablePred p] (l : List α) :
    tally (fun a => if p a then 1 else 0) l=(l.filter fun a => decide (p a)).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold tally at *
    rw [List.map_cons,List.sum_cons,ih]
    by_cases e : p a <;> simp [e,Nat.add_comm]

theorem strata_iff {m : Nat} {A B : List Nat} (hm : 1≤m) (k b : Nat) :
    (A,B)∈strata m k b ↔ IsCollision m A B ∧ JungEntry.y (N m) m∈A ∧
      shared (A,B)=k ∧ A.length=b+k+1 ∧ B.length=b+k := by
  rw [strata,List.mem_filter,decide_eq_true_eq,pairs_iff hm]
  constructor
  · rintro ⟨⟨h,y,_⟩,t⟩; exact ⟨h,y,t⟩
  · rintro ⟨h,y,t⟩
    have p : (A,B)∈collisionPairs m := by
      rcases (pairs_orientation hm).1.mp h with a|a
      · exact a
      exact False.elim (((pairs_iff hm).mp a).2.2 y)
    exact ⟨(pairs_iff hm).mp p,t⟩

theorem pairs_diff {m : Nat} {p : PairCode.Pair} (hm : 1≤m) (e : p∈collisionPairs m) :
    p.1.length=p.2.length+1 ∧ PairCode.distance p+2*shared p=p.1.length+p.2.length ∧
    PairCode.distance p≤N m := by
  obtain ⟨q,g,rfl⟩ := List.mem_map.mp e
  obtain ⟨f,s,t⟩ := List.mem_flatMap.mp g
  have h := pair_sizes hm s t
  have d := distance_row hm s t
  have nd := replacement_nodup hm (Nat.le_of_lt (bias_thresholds_ordered hm).1)
  have l := shared_le (rejoin m q)
  have a := ((pairs_iff (A:=(rejoin m q).1) (B:=(rejoin m q).2) hm).mp e).1.1
  have u : shared (rejoin m q)≤(rejoin m q).2.length :=
    shared_bound (k:=(rejoin m q).2) (a.nodup nd)
  dsimp only at h
  unfold PairCode.distance at *
  omega

theorem strata_level {m : Nat} (hm : 1≤m) (k b : Nat) :
    (strata m k b).length=levelSum m k (fun z => if z+2*b+1=N m then 1 else 0) := by
  unfold strata levelSum
  rw [←tally_select]
  apply tally_congr
  intro p e
  have t := pairs_diff hm e
  dsimp only
  by_cases a : shared p=k
  · rw [if_pos a]; split <;> split <;> omega
  rw [if_neg a,if_neg (by omega : ¬(shared p=k ∧ p.1.length=b+k+1 ∧ p.2.length=b+k))]

theorem class_profile {m : Nat} (hm : 2≤m) (k b : Nat) :
    ((strata m k b).length:Int)=
      (if b=2*m+7 then
        (binom (T m-1) k:Int)*(reflCount (m-2) 1+reflCount (m-2) 2)
       else 0) +
      (if b=2*m+8 then (binom (T m-3) k:Int)*reflCount (m-2) 2 else 0) := by
  have lo := tri_mono hm
  change 3≤T m at lo
  have s := first_dimension_size hm
  rw [strata_level (by omega : 1≤m),level_closed hm]
  by_cases a : b=2*m+7
  · rw [if_pos a,if_neg (by omega : ¬b=2*m+8),if_pos (by omega : T m-1+2*b+1=N m),
      if_neg (by omega : ¬T m-3+2*b+1=N m)]
    simp
  by_cases u : b=2*m+8
  · rw [if_neg a,if_pos u,if_neg (by omega : ¬T m-1+2*b+1=N m),
      if_pos (by omega : T m-3+2*b+1=N m)]
    simp
  rw [if_neg a,if_neg u,if_neg (by omega : ¬T m-1+2*b+1=N m),
    if_neg (by omega : ¬T m-3+2*b+1=N m)]
  simp

theorem class_first (k b : Nat) :
    (strata 1 k b).length=if b=9 then binom 1 k else 0 := by
  rw [strata_level (by decide : 1≤1),level_decode (by decide : 1≤1),startList,if_pos rfl,
    tally,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    show blanks firstRow (N 1)=1 by decide +kernel,show N 1=20 by rfl]
  by_cases t : b=9
  · rw [if_pos t,if_pos (by omega : 1+2*b+1=20),Nat.one_mul,Nat.add_zero]
  rw [if_neg t,if_neg (by omega : ¬1+2*b+1=20),Nat.zero_mul,Nat.add_zero]

#print axioms tally_select
#print axioms strata_iff
#print axioms pairs_diff
#print axioms strata_level
#print axioms class_profile
#print axioms class_first
end CGGap
