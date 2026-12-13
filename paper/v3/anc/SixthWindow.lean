import SixthChecks
import SixthXY21
namespace Sixth
open Early GapRollback JungPersistence JungEntry ConwayGuy
set_option maxHeartbeats 2000000

theorem singles {n : Nat} (lo : 48≤n) (hi : n≤58) :
    Checks n ((cgU n-delta 6 : Nat) : Int) ∧ Checks n (y n 6) := by
  rw [(xy_values lo).1,(xy_values lo).2]
  have hn : n=48 ∨ n=49 ∨ n=50 ∨ n=51 ∨ n=52 ∨ n=53 ∨ n=54 ∨ n=55 ∨ n=56 ∨ n=57 ∨ n=58 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · constructor
    · refine ⟨?_,?_,?_,?_,?_⟩
      · rw [s48,w48]; decide
      · rw [s48,w48]; decide
      · rw [w48]; exact moveTo _ _ caseX48b0 (by decide)
      · rw [w48]; exact moveTo _ _ caseX48b1 (by decide)
      · rw [w48]; exact moveTo _ _ caseX48b2 (by decide)
    · refine ⟨?_,?_,?_,?_,?_⟩
      · rw [s48,w48]; decide
      · rw [s48,w48]; decide
      · rw [w48]; exact moveTo _ _ caseY48b0 (by decide)
      · rw [w48]; exact moveTo _ _ caseY48b1 (by decide)
      · rw [w48]; exact moveTo _ _ caseY48b2 (by decide)
  · constructor
    · refine ⟨?_,?_,?_,?_,?_⟩
      · rw [s49,w49]; decide
      · rw [s49,w49]; decide
      · rw [w49]; exact moveTo _ _ caseX49b0 (by decide)
      · rw [w49]; exact moveTo _ _ caseX49b1 (by decide)
      · rw [w49]; exact moveTo _ _ caseX49b2 (by decide)
    · refine ⟨?_,?_,?_,?_,?_⟩
      · rw [s49,w49]; decide
      · rw [s49,w49]; decide
      · rw [w49]; exact moveTo _ _ caseY49b0 (by decide)
      · rw [w49]; exact moveTo _ _ caseY49b1 (by decide)
      · rw [w49]; exact moveTo _ _ caseY49b2 (by decide)
  · constructor
    · refine ⟨?_,?_,?_,?_,?_⟩
      · rw [s50,w50]; decide
      · rw [s50,w50]; decide
      · rw [w50]; exact moveTo _ _ caseX50b0 (by decide)
      · rw [w50]; exact moveTo _ _ caseX50b1 (by decide)
      · rw [w50]; exact moveTo _ _ caseX50b2 (by decide)
    · refine ⟨?_,?_,?_,?_,?_⟩
      · rw [s50,w50]; decide
      · rw [s50,w50]; decide
      · rw [w50]; exact moveTo _ _ caseY50b0 (by decide)
      · rw [w50]; exact moveTo _ _ caseY50b1 (by decide)
      · rw [w50]; exact moveTo _ _ caseY50b2 (by decide)
  · constructor
    · refine ⟨?_,?_,?_,?_,?_⟩
      · rw [s51,w51]; decide
      · rw [s51,w51]; decide
      · rw [w51]; exact moveTo _ _ caseX51b0 (by decide)
      · rw [w51]; exact moveTo _ _ caseX51b1 (by decide)
      · rw [w51]; exact moveTo _ _ caseX51b2 (by decide)
    · refine ⟨?_,?_,?_,?_,?_⟩
      · rw [s51,w51]; decide
      · rw [s51,w51]; decide
      · rw [w51]; exact moveTo _ _ caseY51b0 (by decide)
      · rw [w51]; exact moveTo _ _ caseY51b1 (by decide)
      · rw [w51]; exact moveTo _ _ caseY51b2 (by decide)
  · constructor
    · refine ⟨?_,?_,?_,?_,?_⟩
      · rw [s52,w52]; decide
      · rw [s52,w52]; decide
      · rw [w52]; exact moveTo _ _ caseX52b0 (by decide)
      · rw [w52]; exact moveTo _ _ caseX52b1 (by decide)
      · rw [w52]; exact moveTo _ _ caseX52b2 (by decide)
    · refine ⟨?_,?_,?_,?_,?_⟩
      · rw [s52,w52]; decide
      · rw [s52,w52]; decide
      · rw [w52]; exact moveTo _ _ caseY52b0 (by decide)
      · rw [w52]; exact moveTo _ _ caseY52b1 (by decide)
      · rw [w52]; exact moveTo _ _ caseY52b2 (by decide)
  · constructor
    · refine ⟨?_,?_,?_,?_,?_⟩
      · rw [s53,w53]; decide
      · rw [s53,w53]; decide
      · rw [w53]; exact moveTo _ _ caseX53b0 (by decide)
      · rw [w53]; exact moveTo _ _ caseX53b1 (by decide)
      · rw [w53]; exact moveTo _ _ caseX53b2 (by decide)
    · refine ⟨?_,?_,?_,?_,?_⟩
      · rw [s53,w53]; decide
      · rw [s53,w53]; decide
      · rw [w53]; exact moveTo _ _ caseY53b0 (by decide)
      · rw [w53]; exact moveTo _ _ caseY53b1 (by decide)
      · rw [w53]; exact moveTo _ _ caseY53b2 (by decide)
  · constructor
    · refine ⟨?_,?_,?_,?_,?_⟩
      · rw [s54,w54]; decide
      · rw [s54,w54]; decide
      · rw [w54]; exact moveTo _ _ caseX54b0 (by decide)
      · rw [w54]; exact moveTo _ _ caseX54b1 (by decide)
      · rw [w54]; exact moveTo _ _ caseX54b2 (by decide)
    · refine ⟨?_,?_,?_,?_,?_⟩
      · rw [s54,w54]; decide
      · rw [s54,w54]; decide
      · rw [w54]; exact moveTo _ _ caseY54b0 (by decide)
      · rw [w54]; exact moveTo _ _ caseY54b1 (by decide)
      · rw [w54]; exact moveTo _ _ caseY54b2 (by decide)
  · constructor
    · refine ⟨?_,?_,?_,?_,?_⟩
      · rw [s55,w55]; decide
      · rw [s55,w55]; decide
      · rw [w55]; exact moveTo _ _ caseX55b0 (by decide)
      · rw [w55]; exact moveTo _ _ caseX55b1 (by decide)
      · rw [w55]; exact moveTo _ _ caseX55b2 (by decide)
    · refine ⟨?_,?_,?_,?_,?_⟩
      · rw [s55,w55]; decide
      · rw [s55,w55]; decide
      · rw [w55]; exact moveTo _ _ caseY55b0 (by decide)
      · rw [w55]; exact moveTo _ _ caseY55b1 (by decide)
      · rw [w55]; exact moveTo _ _ caseY55b2 (by decide)
  · constructor
    · refine ⟨?_,?_,?_,?_,?_⟩
      · rw [s56,w56]; decide
      · rw [s56,w56]; decide
      · rw [w56]; exact moveTo _ _ caseX56b0 (by decide)
      · rw [w56]; exact moveTo _ _ caseX56b1 (by decide)
      · rw [w56]; exact moveTo _ _ caseX56b2 (by decide)
    · refine ⟨?_,?_,?_,?_,?_⟩
      · rw [s56,w56]; decide
      · rw [s56,w56]; decide
      · rw [w56]; exact moveTo _ _ caseY56b0 (by decide)
      · rw [w56]; exact moveTo _ _ caseY56b1 (by decide)
      · rw [w56]; exact moveTo _ _ caseY56b2 (by decide)
  · constructor
    · refine ⟨?_,?_,?_,?_,?_⟩
      · rw [s57,w57]; decide
      · rw [s57,w57]; decide
      · rw [w57]; exact moveTo _ _ caseX57b0 (by decide)
      · rw [w57]; exact moveTo _ _ caseX57b1 (by decide)
      · rw [w57]; exact moveTo _ _ caseX57b2 (by decide)
    · refine ⟨?_,?_,?_,?_,?_⟩
      · rw [s57,w57]; decide
      · rw [s57,w57]; decide
      · rw [w57]; exact moveTo _ _ caseY57b0 (by decide)
      · rw [w57]; exact moveTo _ _ caseY57b1 (by decide)
      · rw [w57]; exact moveTo _ _ caseY57b2 (by decide)
  · constructor
    · refine ⟨?_,?_,?_,?_,?_⟩
      · rw [s58,w58]; decide
      · rw [s58,w58]; decide
      · rw [w58]; exact moveTo _ _ caseX58b0 (by decide)
      · rw [w58]; exact moveTo _ _ caseX58b1 (by decide)
      · rw [w58]; exact moveTo _ _ caseX58b2 (by decide)
    · refine ⟨?_,?_,?_,?_,?_⟩
      · rw [s58,w58]; decide
      · rw [s58,w58]; decide
      · rw [w58]; exact moveTo _ _ caseY58b0 (by decide)
      · rw [w58]; exact moveTo _ _ caseY58b1 (by decide)
      · rw [w58]; exact moveTo _ _ caseY58b2 (by decide)

theorem no_single {n : Nat} (lo : 48≤n) (hi : n≤58) :
    ¬ FixedTotal.InD (core n n) (cgU n-delta 6) ∧
    ¬ FixedTotal.InD (core n n) (y n 6) :=
  ⟨checks_sound (singles lo hi).1, checks_sound (singles lo hi).2⟩

theorem window {n : Nat} (lo : 48≤n) (hi : n≤58) :
    (sums (replacement 6 n)).Nodup :=
  close_window lo hi (singles lo hi).1 (singles lo hi).2

theorem first_collision {n : Nat} (lo : 48≤n) :
    ¬ (sums (replacement 6 n)).Nodup ↔ 59≤n := by
  constructor
  · intro bad
    exact Classical.byContradiction fun h => bad (window lo (by omega))
  · intro hn
    exact persistent_collision (m:=6) (by decide) (Nat.le_trans (by decide : N 6≤59) hn)

theorem valid_iff {n : Nat} (hn : 3≤n) :
    y n 6 < benchmark n ∧ (sums (replacement 6 n)).Nodup ↔ 48≤n ∧ n≤58 := by
  rw [entry_iff (m:=6) (by decide) hn, show K 6+3=48 by decide]
  constructor
  · rintro ⟨lo,ok⟩
    refine ⟨lo,?_⟩
    by_cases h : 59≤n
    · exact False.elim (((first_collision lo).2 h) ok)
    omega
  · exact fun h => ⟨h.1,window h.1 h.2⟩

#print axioms no_single
#print axioms window
#print axioms first_collision
#print axioms valid_iff
end Sixth

