import GapFamily
namespace CGGap
open ConwayGuy JungPersistence

def Valid (m n : Nat) : Prop :=
  1≤m ∧ JungEntry.y n m<JungEntry.benchmark n ∧ (sums (replacement m n)).Nodup

theorem index_strict {a b : Nat} (lt : a<b) : JungEntry.K a<JungEntry.K b := by
  induction lt with
  | refl => rw [JungEntry.next]; omega
  | @step b h ih => rw [JungEntry.next]; omega

theorem entry_floor {m : Nat} (hm : 1≤m) : 10≤JungEntry.K m := by
  by_cases e : m=1
  · subst m; decide
  have := index_strict (show 1<m by omega)
  have z : JungEntry.K 1=10 := by decide
  omega

theorem valid_window (m n : Nat) (hn : 3≤n) :
    Valid m n ↔ 1≤m ∧ Early.E m≤n ∧ n<N m := by
  unfold Valid
  constructor
  · rintro ⟨hm,h⟩; exact ⟨hm,(valid_iff_all hm hn).mp h⟩
  · rintro ⟨hm,h⟩; exact ⟨hm,(valid_iff_all hm hn).mpr h⟩

theorem next_intersection {m : Nat} (hm : 1≤m) :
    N m=Early.E (m+1)+(if m=1 then 2 else 1) := by
  unfold N Early.E
  split
  · next h => subst m; decide
  · omega

/-- In every dimension from 13 onwards at least one offset works. -/
theorem cover {n : Nat} (hn : 13≤n) : ∃ m, Valid m n := by
  induction hn with
  | refl => exact ⟨1,(valid_window 1 13 (by decide)).mpr (by decide)⟩
  | @step n hn ih =>
    change 13≤n at hn
    obtain ⟨m,g⟩ := ih
    obtain ⟨hm,e,u⟩ := (valid_window m n (by omega)).mp g
    by_cases t : n+1<N m
    · exact ⟨m,(valid_window m (n+1) (by omega)).mpr ⟨hm,by omega,t⟩⟩
    have a := next_intersection hm
    have b := next_intersection (show 1≤m+1 by omega)
    have z : Early.E (m+1+1)=Early.E (m+1)+(m+1+4) := by
      unfold Early.E; rw [JungEntry.next (m+1)]; omega
    exact ⟨m+1,(valid_window (m+1) (n+1) (by omega)).mpr ⟨by omega,by split at a <;> omega,by split at a <;> omega⟩⟩

theorem has_valid_iff {n : Nat} (hn : 3≤n) : (∃ m, Valid m n) ↔ 13≤n := by
  refine ⟨?_,cover⟩
  rintro ⟨m,g⟩
  obtain ⟨hm,e,_⟩ := (valid_window m n hn).mp g
  have := entry_floor hm
  unfold Early.E at e; omega

/-- Any two successful indices at the same dimension are consecutive.
Only the first transition allows a second dimension in the overlap. -/
theorem overlap_iff {a b n : Nat} (hn : 3≤n) (lt : a<b) :
    Valid a n ∧ Valid b n ↔
      1≤a ∧ b=a+1 ∧ (n=Early.E b ∨ (a=1 ∧ n=19)) := by
  rw [valid_window _ _ hn,valid_window _ _ hn]
  constructor
  · rintro ⟨⟨ha,_,na⟩,⟨_,eb,_⟩⟩
    have g := next_intersection ha
    have eq : b=a+1 := by
      by_cases z : b=a+1
      · exact z
      have d := JungEntry.next (a+1)
      have k : JungEntry.K (a+1+1)≤JungEntry.K b := by
        by_cases e : b=a+1+1
        · rw [e]; exact Nat.le_refl _
        have := index_strict (show a+1+1<b by omega); omega
      unfold Early.E at g eb
      split at g <;> omega
    subst b
    refine ⟨ha,rfl,?_⟩
    by_cases e : a=1
    · subst a; have x : Early.E (1+1)=18 := by decide
      rw [if_pos rfl] at g; omega
    rw [if_neg e] at g; omega
  · rintro ⟨ha,rfl,h⟩
    have hb := next_intersection (show 1≤a+1 by omega)
    have ga := next_intersection ha
    have step : Early.E (a+1)=Early.E a+(a+4) := by
      unfold Early.E; rw [JungEntry.next]; omega
    have step' : Early.E (a+1+1)=Early.E (a+1)+(a+1+4) := by
      unfold Early.E; rw [JungEntry.next (a+1)]; omega
    rcases h with rfl|⟨rfl,rfl⟩
    · split at ga <;> omega
    · decide

theorem no_three {a b c n : Nat} (hn : 3≤n) (ab : a<b) (bc : b<c)
    (va : Valid a n) (vc : Valid c n) : False := by
  have := ((overlap_iff hn (show a<c by omega)).mp ⟨va,vc⟩).2.1
  omega

theorem lower_index_better {a b : Nat} (ha : 1≤a) (lt : a<b) (n : Nat) :
    JungEntry.y n a<JungEntry.y n b := by
  have := cgU_mono (entry_floor ha)
  have := cgU_strictMono (index_strict lt)
  have x : cgU 10=309 := by decide
  unfold JungEntry.y JungEntry.delta
  omega

#print axioms valid_window
#print axioms next_intersection
#print axioms cover
#print axioms has_valid_iff
#print axioms overlap_iff
#print axioms no_three
#print axioms lower_index_better
end CGGap
