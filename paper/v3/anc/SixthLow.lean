import SixthRow11
namespace Sixth
open Early GapRollback JungPersistence JungEntry ConwayGuy
theorem no_low_bias {n : Nat} {f : Sign} (lo : 48≤n) (hi : n≤58)
    (g : Gap n (target 6) f)
    (b : moment f unitWeight n = 0 ∨ moment f unitWeight n = -1) : False := by
  have v := g.2
  rw [expand] at v
  have td : target 6 = 16741609256306 := by unfold target; rw [show K 6=45 by decide,w45]; decide
  have hn : n=48 ∨ n=49 ∨ n=50 ∨ n=51 ∨ n=52 ∨ n=53 ∨ n=54 ∨ n=55 ∨ n=56 ∨ n=57 ∨ n=58 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [w48] at v
    rcases b with h|h
    · rw [h] at v
      exact q48_0 f g.1 h (by omega)
    · rw [h] at v
      exact q48_1 f g.1 h (by omega)
  · rw [w49] at v
    rcases b with h|h
    · rw [h] at v
      exact q49_0 f g.1 h (by omega)
    · rw [h] at v
      exact q49_1 f g.1 h (by omega)
  · rw [w50] at v
    rcases b with h|h
    · rw [h] at v
      exact q50_0 f g.1 h (by omega)
    · rw [h] at v
      exact q50_1 f g.1 h (by omega)
  · rw [w51] at v
    rcases b with h|h
    · rw [h] at v
      exact q51_0 f g.1 h (by omega)
    · rw [h] at v
      exact q51_1 f g.1 h (by omega)
  · rw [w52] at v
    rcases b with h|h
    · rw [h] at v
      exact q52_0 f g.1 h (by omega)
    · rw [h] at v
      exact q52_1 f g.1 h (by omega)
  · rw [w53] at v
    rcases b with h|h
    · rw [h] at v
      exact q53_0 f g.1 h (by omega)
    · rw [h] at v
      exact q53_1 f g.1 h (by omega)
  · rw [w54] at v
    rcases b with h|h
    · rw [h] at v
      exact q54_0 f g.1 h (by omega)
    · rw [h] at v
      exact q54_1 f g.1 h (by omega)
  · rw [w55] at v
    rcases b with h|h
    · rw [h] at v
      exact q55_0 f g.1 h (by omega)
    · rw [h] at v
      exact q55_1 f g.1 h (by omega)
  · rw [w56] at v
    rcases b with h|h
    · rw [h] at v
      exact q56_0 f g.1 h (by omega)
    · rw [h] at v
      exact q56_1 f g.1 h (by omega)
  · rw [w57] at v
    rcases b with h|h
    · rw [h] at v
      exact q57_0 f g.1 h (by omega)
    · rw [h] at v
      exact q57_1 f g.1 h (by omega)
  · rw [w58] at v
    rcases b with h|h
    · rw [h] at v
      exact q58_0 f g.1 h (by omega)
    · rw [h] at v
      exact q58_1 f g.1 h (by omega)

theorem necessary {n : Nat} {f : Sign} (lo : 48≤n) (hi : n≤58)
    (g : Gap n (target 6) f) : moment f unitWeight n=1 ∧ 56≤n := by
  rcases bias_window lo hi g with a|b|c
  · exact False.elim (no_low_bias lo hi g (Or.inr a))
  · exact False.elim (no_low_bias lo hi g (Or.inl b))
  · exact c
#print axioms no_low_bias
#print axioms necessary
end Sixth
