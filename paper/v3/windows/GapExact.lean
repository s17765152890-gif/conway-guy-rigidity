import GapPre
namespace CGGap
open ConwayGuy JungPersistence

/-- The offset lies strictly between two consecutive sequence terms. -/
theorem delta_bracket {m : Nat} (hm : 1≤m) :
    cgU (JungEntry.K m-1)<JungEntry.delta m ∧ JungEntry.delta m<cgU (JungEntry.K m) := by
  have k := entry_floor hm
  have large := cgU_mono (show 9≤JungEntry.K m-1 by omega)
  have nine : cgU 9=161 := by decide
  have g := JungEntry.growth (JungEntry.K m-1)
  rw [Nat.sub_add_cancel (by omega : 1≤JungEntry.K m)] at g
  unfold JungEntry.delta; omega

/-- The two new entries are positive precisely from K, three dimensions
before the height benchmark is met. -/
theorem positive_iff {m : Nat} (hm : 1≤m) (n : Nat) :
    0<cgU n-JungEntry.delta m ↔ JungEntry.K m≤n := by
  have g := delta_bracket hm
  constructor
  · intro pos
    by_cases e : JungEntry.K m≤n
    · exact e
    have := cgU_mono (show n≤JungEntry.K m-1 by omega)
    omega
  · intro le
    have := cgU_mono le
    omega

/-- Sharp collision law in the entire domain where the pair is positive. -/
theorem from_K {m n : Nat} (hm : 1≤m) (kn : JungEntry.K m≤n) :
    ¬(sums (replacement m n)).Nodup ↔ N m≤n := by
  by_cases he : Early.E m≤n
  · exact first_collision_all hm he
  constructor
  · intro bad
    exfalso
    have k := entry_floor hm
    have ne := entry_before hm
    by_cases e : JungEntry.K m=n
    · subst n
      exact no_hit_diagonal (by omega) (collision_hit hm (Nat.le_refl _) bad)
    by_cases small : m≤2
    · exact small_pre (show m=1 ∨ m=2 by omega) (by omega) (by omega) bad
    have a := JungEntry.next m
    unfold Early.E at he
    exact no_hit_before (show 3≤m by omega) kn (by omega) (collision_hit hm kn bad)
  · exact persistent_collision hm

/-- At n<K the natural subtraction would insert zero, giving a collision.
The right hand side is an exact interval, with no hypothesis on n. -/
theorem distinct_iff {m : Nat} (hm : 1≤m) (n : Nat) :
    (sums (replacement m n)).Nodup ↔ JungEntry.K m≤n ∧ n<N m := by
  constructor
  · intro nd
    have pos := (row_of_sums nd).2 (cgU n-JungEntry.delta m)
      (List.mem_cons.mpr (Or.inr List.mem_cons_self))
    have kn := (positive_iff hm n).mp pos
    exact ⟨kn,Nat.not_le.mp (fun le => (from_K hm kn).mpr le nd)⟩
  · rintro ⟨kn,below⟩
    apply Classical.byContradiction; intro bad
    exact Nat.not_le.mpr below ((from_K hm kn).mp bad)

/-- Both windows displayed together in closed arithmetic form. -/
theorem windows {m : Nat} (hm : 1≤m) (n : Nat) :
    let a := (m+3)*(m+4)/2
    let b := if m=1 then 20 else (m+4)*(m+5)/2+4
    ((sums (replacement m n)).Nodup ↔ a≤n ∧ n<b) ∧
      (Below n (replacement m n) ↔ a+3≤n ∧ n<b) := by
  refine ⟨distinct_iff hm n,?_⟩
  by_cases hn : 3≤n
  · exact below_iff hm hn
  change Below n (replacement m n) ↔ JungEntry.K m+3≤n ∧ n<N m
  have k := entry_floor hm
  constructor
  · intro h; have := (distinct_iff hm n).mp h.distinct; omega
  · intro h; omega

#print axioms delta_bracket
#print axioms positive_iff
#print axioms from_K
#print axioms distinct_iff
#print axioms windows
end CGGap
