import SeventhCert32
namespace Seventh
open Sixth Early GapRollback JungPersistence JungEntry ConwayGuy
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
theorem window {n : Nat} (lo : 58≤n) (hi : n≤69) :
    (sums (replacement 7 n)).Nodup := by
  have hn : n=58 ∨ n=59 ∨ n=60 ∨ n=61 ∨ n=62 ∨ n=63 ∨ n=64 ∨ n=65 ∨ n=66 ∨ n=67 ∨ n=68 ∨ n=69 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply close_window lo
    · rw [w58]; exact rowX58
    · rw [w58]; exact rowY58
    · exact rowD58
  · apply close_window lo
    · rw [w59]; exact rowX59
    · rw [w59]; exact rowY59
    · exact rowD59
  · apply close_window lo
    · rw [w60]; exact rowX60
    · rw [w60]; exact rowY60
    · exact rowD60
  · apply close_window lo
    · rw [w61]; exact rowX61
    · rw [w61]; exact rowY61
    · exact rowD61
  · apply close_window lo
    · rw [w62]; exact rowX62
    · rw [w62]; exact rowY62
    · exact rowD62
  · apply close_window lo
    · rw [w63]; exact rowX63
    · rw [w63]; exact rowY63
    · exact rowD63
  · apply close_window lo
    · rw [w64]; exact rowX64
    · rw [w64]; exact rowY64
    · exact rowD64
  · apply close_window lo
    · rw [w65]; exact rowX65
    · rw [w65]; exact rowY65
    · exact rowD65
  · apply close_window lo
    · rw [w66]; exact rowX66
    · rw [w66]; exact rowY66
    · exact rowD66
  · apply close_window lo
    · rw [w67]; exact rowX67
    · rw [w67]; exact rowY67
    · exact rowD67
  · apply close_window lo
    · rw [w68]; exact rowX68
    · rw [w68]; exact rowY68
    · exact rowD68
  · apply close_window lo
    · rw [w69]; exact rowX69
    · rw [w69]; exact rowY69
    · exact rowD69

theorem collision70 : ¬ (sums (replacement 7 70)).Nodup :=
  persistent_collision (m:=7) (by decide) (by decide)

theorem first_collision {n : Nat} (lo : 58≤n) :
    ¬ (sums (replacement 7 n)).Nodup ↔ 70≤n := by
  constructor
  · intro bad
    exact Classical.byContradiction fun h => bad (window lo (by omega))
  · intro hn
    exact persistent_collision (m:=7) (by decide) (Nat.le_trans (by decide : N 7≤70) hn)

theorem valid_iff {n : Nat} (hn : 3≤n) :
    y n 7 < benchmark n ∧ (sums (replacement 7 n)).Nodup ↔ 58≤n ∧ n≤69 := by
  rw [entry_iff (m:=7) (by decide) hn, show K 7+3=58 by decide]
  constructor
  · rintro ⟨lo,ok⟩
    refine ⟨lo,?_⟩
    by_cases h : 70≤n
    · exact False.elim (((first_collision lo).2 h) ok)
    omega
  · exact fun h => ⟨h.1,window h.1 h.2⟩
#print axioms window
#print axioms collision70
#print axioms first_collision
#print axioms valid_iff
end Seventh
