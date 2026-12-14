import GapSmallWindow
namespace CGGap
open BohmanWindow ConwayGuy JungPersistence

/-- Sharp first collision, starting at the height-entry threshold, including
the exceptional first offset and the second offset. -/
theorem first_collision_all {m n : Nat} (hm : 1≤m) (he : Early.E m≤n) :
    ¬(sums (replacement m n)).Nodup ↔ N m≤n := by
  by_cases large : 3≤m
  · exact first_collision large he
  constructor
  · intro bad
    apply Classical.byContradiction
    intro e
    have up : n<N m := by omega
    have small := small_inputs (show m=1 ∨ m=2 by omega) he up
    unfold Early.E at he
    have lo : 10≤JungEntry.K m := by rcases (show m=1 ∨ m=2 by omega) with rfl|rfl <;> decide
    have u := cgU_mono lo
    have ku := cgU_mono (show JungEntry.K m≤n by omega)
    have h10 : cgU 10=309 := by decide
    have lt : cgU n-JungEntry.delta m<JungEntry.y n m := by
      unfold JungEntry.y JungEntry.delta; omega
    have total : cgU n-JungEntry.delta m+JungEntry.y n m=cgU n+(cgU n-2) := by
      unfold JungEntry.y JungEntry.delta; omega
    have test := FixedTotal.three_tests (Early.original n (by omega)) total (Nat.ne_of_lt lt)
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt lt),Nat.zero_add] at test
    exact bad (test.mpr small)
  · exact persistent_collision hm

/-- The previously defined search for an early collision has no solution. -/
theorem no_early_collision {m : Nat} (hm : 1≤m) : ¬Early.EarlyCollision m := by
  rintro ⟨n,lo,hi,bad⟩
  exact Nat.not_le.mpr hi ((first_collision_all hm lo).mp bad)

/-- The two simultaneous conditions use the original height benchmark
and the full list of subset sums. -/
theorem valid_iff_all {m n : Nat} (hm : 1≤m) (hn : 3≤n) :
    JungEntry.y n m < JungEntry.benchmark n ∧ (sums (replacement m n)).Nodup ↔
      JungEntry.K m+3≤n ∧ n<N m := by
  rw [JungEntry.entry_iff hm hn]
  constructor
  · rintro ⟨lo,d⟩
    have u : ¬N m≤n := fun x => (first_collision_all hm lo).mpr x d
    exact ⟨lo,by omega⟩
  · rintro ⟨lo,hi⟩
    refine ⟨lo,?_⟩
    apply Classical.byContradiction
    intro no
    have := (first_collision_all hm lo).mp no
    omega

theorem entry_before {m : Nat} (hm : 1≤m) : Early.E m<N m := by
  unfold Early.E N
  split
  · next e => subst m; decide
  · rw [JungEntry.next]; omega

/-- The claimed onset is attained, and every dimension from entry
up to but excluding that onset has distinct subset sums. -/
theorem sharp_onset {m : Nat} (hm : 1≤m) :
    Early.E m<N m ∧ ¬(sums (replacement m (N m))).Nodup ∧
    ∀ n, Early.E m≤n → n<N m → (sums (replacement m n)).Nodup := by
  refine ⟨entry_before hm,persistent_collision hm (Nat.le_refl _),?_⟩
  intro n lo hi
  apply Classical.byContradiction
  intro bad
  exact Nat.not_le.mpr hi ((first_collision_all hm lo).mp bad)

#print axioms first_collision_all
#print axioms no_early_collision
#print axioms valid_iff_all
#print axioms entry_before
#print axioms sharp_onset
end CGGap
