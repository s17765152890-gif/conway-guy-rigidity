import EighthCert41
namespace Eighth
open Sixth Seventh Early GapRollback JungPersistence JungEntry ConwayGuy
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
theorem window {n : Nat} (lo : 69≤n) (hi : n≤81) :
    (sums (replacement 8 n)).Nodup := by
  have hn : n=69 ∨ n=70 ∨ n=71 ∨ n=72 ∨ n=73 ∨ n=74 ∨ n=75 ∨ n=76 ∨ n=77 ∨ n=78 ∨ n=79 ∨ n=80 ∨ n=81 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply close_window lo
    · rw [w69]; exact rowX69
    · rw [w69]; exact rowY69
    · exact rowD69
  · apply close_window lo
    · rw [w70]; exact rowX70
    · rw [w70]; exact rowY70
    · exact rowD70
  · apply close_window lo
    · rw [w71]; exact rowX71
    · rw [w71]; exact rowY71
    · exact rowD71
  · apply close_window lo
    · rw [w72]; exact rowX72
    · rw [w72]; exact rowY72
    · exact rowD72
  · apply close_window lo
    · rw [w73]; exact rowX73
    · rw [w73]; exact rowY73
    · exact rowD73
  · apply close_window lo
    · rw [w74]; exact rowX74
    · rw [w74]; exact rowY74
    · exact rowD74
  · apply close_window lo
    · rw [w75]; exact rowX75
    · rw [w75]; exact rowY75
    · exact rowD75
  · apply close_window lo
    · rw [w76]; exact rowX76
    · rw [w76]; exact rowY76
    · exact rowD76
  · apply close_window lo
    · rw [w77]; exact rowX77
    · rw [w77]; exact rowY77
    · exact rowD77
  · apply close_window lo
    · rw [w78]; exact rowX78
    · rw [w78]; exact rowY78
    · exact rowD78
  · apply close_window lo
    · rw [w79]; exact rowX79
    · rw [w79]; exact rowY79
    · exact rowD79
  · apply close_window lo
    · rw [w80]; exact rowX80
    · rw [w80]; exact rowY80
    · exact rowD80
  · apply close_window lo
    · rw [w81]; exact rowX81
    · rw [w81]; exact rowY81
    · exact rowD81

theorem collision82 : ¬ (sums (replacement 8 82)).Nodup :=
  persistent_collision (m:=8) (by decide) (by decide)

theorem first_collision {n : Nat} (lo : 69≤n) :
    ¬ (sums (replacement 8 n)).Nodup ↔ 82≤n := by
  constructor
  · intro bad
    exact Classical.byContradiction fun h => bad (window lo (by omega))
  · intro hn
    exact persistent_collision (m:=8) (by decide) (Nat.le_trans (by decide : N 8≤82) hn)

theorem valid_iff {n : Nat} (hn : 3≤n) :
    y n 8 < benchmark n ∧ (sums (replacement 8 n)).Nodup ↔ 69≤n ∧ n≤81 := by
  rw [entry_iff (m:=8) (by decide) hn, show K 8+3=69 by decide]
  constructor
  · rintro ⟨lo,ok⟩
    refine ⟨lo,?_⟩
    by_cases h : 82≤n
    · exact False.elim (((first_collision lo).2 h) ok)
    omega
  · exact fun h => ⟨h.1,window h.1 h.2⟩
#print axioms window
#print axioms collision82
#print axioms first_collision
#print axioms valid_iff
end Eighth
