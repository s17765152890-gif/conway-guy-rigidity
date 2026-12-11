import Scale

namespace ResidueChamber
open Lower Class718 Resonance

def base : List Nat := [148,296,592,587,590,593,594,718]
def model (i j k : Nat) :=
  (66+148*i) :: (106+148*j) :: (137+148*k) :: base

def feasible (i j k : Nat) : Bool :=
  decide (j≤k+1 ∧ i+2≤j+k ∧ 6≤i+j)

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem cells : ∀ (i j : Fin 5) (k : Fin 4),
    works (model i j k) = feasible i j k := by decide

theorem chamber {i j k : Nat} (hi : i<5) (hj : j<5) (hk : k<4) :
    (sums (model i j k)).Nodup ↔ j≤k+1 ∧ i+2≤j+k ∧ 6≤i+j := by
  have e := cells ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
  change works (model i j k) = decide (j≤k+1 ∧ i+2≤j+k ∧ 6≤i+j) at e
  exact ⟨fun h => of_decide_eq_true (e.symm.trans (works_complete h)),
    fun h => works_sound (e.trans (decide_eq_true h))⟩

def cellsList : List (Nat × Nat × Nat) := [(2,4,3),(3,3,2),(3,3,3),(3,4,3),(4,3,3),(4,4,3)]

private theorem lattice : ∀ (i j : Fin 5) (k : Fin 4),
    feasible i j k = decide ((i.val,j.val,k.val) ∈ cellsList) := by decide

theorem sixCells {i j k : Nat} (hi : i<5) (hj : j<5) (hk : k<4) :
    (sums (model i j k)).Nodup ↔ (i,j,k) ∈ cellsList := by
  rw [chamber hi hj hk]
  have h := lattice ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
  simpa only [feasible,decide_eq_decide] using h

def overlap (l : List Nat) := (l.filter (fun x => seed.contains x)).length

theorem sevenInChamber {i j k : Nat} (hi : i<5) (hj : j<5) (hk : k<4) :
    ((sums (model i j k)).Nodup ∧ overlap (model i j k)=7) ↔
      (i,j,k)=(3,4,3) ∨ (i,j,k)=(4,3,3) := by
  rw [sixCells hi hj hk]
  have table : ∀ (u v : Fin 5) (w : Fin 4),
    ((u.val,v.val,w.val) ∈ cellsList ∧ overlap (model u v w)=7) ↔
      (u.val,v.val,w.val)=(3,4,3) ∨ (u.val,v.val,w.val)=(4,3,3) := by decide
  exact table ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩

#print axioms chamber
#print axioms sixCells
#print axioms sevenInChamber
end ResidueChamber
