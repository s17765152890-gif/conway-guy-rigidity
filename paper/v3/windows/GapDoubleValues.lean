import GapPairLaw
namespace CGGap
open BohmanWindow ConwayGuy JungPersistence

/-- All subset sums without the large new term, and all with it. -/
def lowerSums (m n : Nat) := sums ((cgU n-JungEntry.delta m)::core n n)
def upperSums (m n : Nat) :=
  (lowerSums m n).map (fun k => k+JungEntry.y n m)

def doubleValues (m n : Nat) := (lowerSums m n).filter (upperSums m n).contains
def supportValues (m n : Nat) :=
  (lowerSums m n).filter (fun k => !(upperSums m n).contains k) ++ upperSums m n

theorem split_sums (m n : Nat) :
    sums (replacement m n)=lowerSums m n++upperSums m n := by
  rw [replacement,sums]; rfl

theorem nd_sides {m n : Nat} (hm : 1≤m) (kn : JungEntry.K m≤n) :
    (lowerSums m n).Nodup ∧ (upperSums m n).Nodup := by
  have a := (singles_always_distinct hm kn).1
  refine ⟨a,?_⟩
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun h e => h (Nat.add_right_cancel e)) a

theorem nd_count {l : List Nat} (h : l.Nodup) (x : Nat) :
    l.count x=if x∈l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ⟨out,k⟩ := List.nodup_cons.mp h
    rw [List.count_cons]
    by_cases e : a=x
    · subst a; simp [List.count_eq_zero.mpr out]
    rw [ih k]
    simp [e,Ne.symm e]

theorem values_spec {m n : Nat} (hm : 1≤m) (kn : JungEntry.K m≤n) :
    (doubleValues m n).Nodup ∧ (supportValues m n).Nodup ∧
    ∀ x, (x∈doubleValues m n ↔ (sums (replacement m n)).count x=2) ∧
      (x∈supportValues m n ↔ x∈sums (replacement m n)) ∧
      (sums (replacement m n)).count x≤2 := by
  obtain ⟨a,b⟩ := nd_sides hm kn
  refine ⟨List.filter_sublist.nodup a,?_,?_⟩
  · refine List.pairwise_append.mpr ⟨List.filter_sublist.nodup a,b,?_⟩
    intro x h y e k
    subst y
    have t := (List.mem_filter.mp h).2
    simp [List.contains_iff_mem,e] at t
  · intro x
    rw [split_sums,List.count_append,nd_count a,nd_count b]
    simp only [supportValues,doubleValues,List.mem_append,List.mem_filter,List.contains_iff_mem,
      Bool.not_eq_true',Bool.eq_false_iff]
    by_cases h : x∈lowerSums m n <;> by_cases k : x∈upperSums m n <;> simp [h,k]

theorem count_split (l : List Nat) (p : Nat → Bool) :
    (l.filter p).length+(l.filter fun x => !(p x)).length=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases e : p a <;> simp [e] <;> omega

theorem sums_size (l : List Nat) : (sums l).length=2^l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [sums,List.length_append,List.length_map,List.length_cons,ih,Nat.pow_succ,Nat.mul_two]

theorem values_total {m n : Nat} (hn : 3≤n) :
    (supportValues m n).length+(doubleValues m n).length=2^n := by
  have h := sums_size (replacement m n)
  have size : (replacement m n).length=n := by
    rw [replacement,List.length_cons,List.length_cons,core_length hn]; omega
  rw [size,split_sums,List.length_append] at h
  have s := count_split (lowerSums m n) (upperSums m n).contains
  rw [supportValues,doubleValues,List.length_append]
  omega

theorem sum_subset {x : Nat} {l : List Nat} (h : x∈sums l) :
    ∃ A : List Nat, A.Sublist l ∧ A.sum=x := by
  induction l generalizing x with
  | nil =>
    rw [sums,List.mem_singleton] at h
    exact ⟨[],List.Sublist.refl _,h.symm⟩
  | cons a l ih =>
    rw [sums,List.mem_append] at h
    rcases h with h|h
    · obtain ⟨A,p,e⟩ := ih h
      exact ⟨A,p.cons a,e⟩
    obtain ⟨k,t,rfl⟩ := List.mem_map.mp h
    obtain ⟨A,p,e⟩ := ih t
    exact ⟨a::A,p.cons₂ a,by rw [List.sum_cons,e,Nat.add_comm]⟩

#print axioms split_sums
#print axioms nd_sides
#print axioms nd_count
#print axioms values_spec
#print axioms count_split
#print axioms sums_size
#print axioms values_total
#print axioms sum_subset
end CGGap
