import Class718

namespace Resonance
open Lower Class718

def K : List Nat := [510,550,587,590,593,594,718]

/-- false selects {d,2d,4d}; true selects {2d,3d,4d}. -/
def triple (twist : Bool) (d : Nat) (k : List Nat) :=
  (if twist then 3*d else d) :: 2*d :: 4*d :: k

theorem works_complete {l : List Nat} (h : (sums l).Nodup) : works l = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_, ih (List.pairwise_append.mp h).1⟩
    cases e : (forbidden t).testBit a with
    | false => rfl
    | true =>
      obtain ⟨u,hu,v,hv,he⟩ := witnesses e
      exact False.elim (separated h hu hv he)

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem scaleRows : [false,true].all (fun b => (List.range 180).all
    (fun d => !(works (triple b d K)) || decide (d=148))) = true := by decide

theorem forcedScale (b : Bool) (d : Nat) (cap : 4*d ≤ 718)
    (h : (sums (triple b d K)).Nodup) : d=148 := by
  have hb : b ∈ [false,true] := by cases b <;> simp
  have row := List.all_eq_true.mp (List.all_eq_true.mp scaleRows b hb) d
    (List.mem_range.mpr (by omega))
  simpa [works_complete h] using row

def permitted (b : Bool) (u : Nat) := u=433 ∨ b=false ∧ u=581
instance (b : Bool) (u : Nat) : Decidable (permitted b u) := by unfold permitted; infer_instance

private theorem insertRows : [false,true].all (fun b => (List.range 719).all
    (fun u => works (u::triple b 148 K) == decide (permitted b u))) = true := by decide

theorem fourthSlot (b : Bool) (u d : Nat) (hu : u ≤ 718) (hd : 4*d ≤ 718) :
    (sums (u::triple b d K)).Nodup ↔ d=148 ∧ permitted b u := by
  have hb : b ∈ [false,true] := by cases b <;> simp
  have row := List.all_eq_true.mp (List.all_eq_true.mp insertRows b hb) u
    (List.mem_range.mpr (by omega))
  have he : works (u::triple b 148 K) = decide (permitted b u) := beq_iff_eq.mp row
  constructor
  · intro h
    have e := forcedScale b d hd (List.pairwise_append.mp h).1
    subst d
    exact ⟨rfl,of_decide_eq_true (he.symm.trans (works_complete h))⟩
  · rintro ⟨rfl,h⟩
    apply works_sound
    simp [he,h]

-- One counterexample after each deletion proves inclusion-minimality for the binary block.
def deletions : List (Nat × Nat) :=
  [(510,16),(550,23),(587,5),(590,5),(593,5),(594,5),(718,32)]

private theorem deletionChecks : deletions.all (fun p => decide (0<p.2 ∧ 4*p.2≤718 ∧ p.2≠148)
    && works (triple false p.2 (K.erase p.1))) = true := by decide

theorem eachCoordinateNeeded (a : Nat) (ha : a ∈ K) :
    ∃ d, 0<d ∧ 4*d≤718 ∧ d≠148 ∧ (sums (triple false d (K.erase a))).Nodup := by
  have keys : deletions.map Prod.fst = K := by decide
  rw [← keys] at ha
  obtain ⟨⟨_,d⟩,hp,rfl⟩ := List.mem_map.mp ha
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp deletionChecks _ hp)
  obtain ⟨hd,hm,hn⟩ := of_decide_eq_true h₁
  exact ⟨d,hd,hm,hn,works_sound h₂⟩

#print axioms forcedScale
#print axioms fourthSlot
#print axioms eachCoordinateNeeded
end Resonance
