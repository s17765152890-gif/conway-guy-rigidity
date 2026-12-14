import GapExact
namespace CGGap
open JungPersistence

private theorem cutoffExists {n : Nat} (hn : 13 ≤ n) :
    ∃ m : Nat, 1 ≤ m ∧ n < N m := by
  obtain ⟨m, h⟩ := cover hn
  obtain ⟨hm, _, hN⟩ := (valid_window m n (by omega)).mp h
  exact ⟨m, hm, hN⟩

private theorem min_cutoff_bounded (n b : Nat) :
    (∃ m, m ≤ b ∧ 1 ≤ m ∧ n < N m) →
    ∃ s, 1 ≤ s ∧ n < N s ∧ ∀ m, 1 ≤ m → n < N m → s ≤ m := by
  induction b with
  | zero => rintro ⟨m, h, hp, _⟩; omega
  | succ b ih =>
    intro h
    by_cases hb : ∃ m, m ≤ b ∧ 1 ≤ m ∧ n < N m
    · exact ih hb
    · obtain ⟨m, hm, hp, hc⟩ := h
      refine ⟨m,hp,hc,?_⟩
      intro q hq hnq
      by_cases hle : m ≤ q
      · exact hle
      · exact False.elim (hb ⟨q,by omega,hq,hnq⟩)

private theorem cutoffMin {n : Nat} (hn : 13 ≤ n) :
    ∃ s, 1 ≤ s ∧ n < N s ∧ ∀ m, 1 ≤ m → n < N m → s ≤ m := by
  obtain ⟨m, hm, hc⟩ := cutoffExists hn
  exact min_cutoff_bounded n m ⟨m,Nat.le_refl _,hm,hc⟩

/-- First positive offset whose collision cutoff follows n. -/
noncomputable def selectOffset (n : Nat) (hn : 13 ≤ n) : Nat :=
  Classical.choose (cutoffMin hn)

private theorem sel_spec {n : Nat} (hn : 13 ≤ n) :
    1 ≤ selectOffset n hn ∧ n < N (selectOffset n hn) ∧
    ∀ m, 1 ≤ m → n < N m → selectOffset n hn ≤ m :=
  Classical.choose_spec (cutoffMin hn)

theorem selectOffset_valid {n : Nat} (hn : 13 ≤ n) : Valid (selectOffset n hn) n := by
  have hs := sel_spec hn
  apply (valid_window _ _ (by omega)).mpr
  refine ⟨hs.1, ?_, hs.2.1⟩
  by_cases he : selectOffset n hn = 1
  · rw [he]
    exact hn
  let a := selectOffset n hn - 1
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hap : a+1 = selectOffset n hn := by dsimp [a]; omega
  have hcut : N a ≤ n := by
    by_cases h : n < N a
    · have hmin := (sel_spec hn).2.2 a ha h
      change selectOffset n hn ≤ a at hmin
      omega
    · omega
  have hi := next_intersection ha
  rw [hap] at hi
  omega

theorem selectOffset_opt {n m : Nat} (hn : 13 ≤ n) (h : Valid m n) :
    selectOffset n hn ≤ m ∧ JungEntry.y n (selectOffset n hn) ≤ JungEntry.y n m := by
  obtain ⟨hm, _, hN⟩ := (valid_window m n (by omega)).mp h
  have hmin := (sel_spec hn).2.2 m hm hN
  change selectOffset n hn ≤ m at hmin
  refine ⟨hmin, ?_⟩
  by_cases e : selectOffset n hn=m
  · exact e ▸ Nat.le_refl _
  have spec := (valid_window _ _ (by omega)).mp (selectOffset_valid hn)
  exact Nat.le_of_lt (lower_index_better spec.1 (by omega) n)

theorem selectOffset_one {n : Nat} (hn : 13 ≤ n) (h : n < 20) :
    selectOffset n hn = 1 := by
  have hN : N 1 = 20 := by decide
  have hmin := (sel_spec hn).2.2 1 (by decide) (by omega)
  have hpos := (selectOffset_valid hn).1
  change selectOffset n hn ≤ 1 at hmin
  omega

#print axioms selectOffset_valid
#print axioms selectOffset_opt
#print axioms selectOffset_one
end CGGap
