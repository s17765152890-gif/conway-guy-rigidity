import GapForkGlue
namespace CGGap
open BohmanWindow ConwayGuy JungPersistence

def readRow (l : List Int) : Sign := fun i => l.getD i 0

def rootA := readRow [0,1,0,0,1,-1,1,1,1,-1]
def rootB := readRow [0,1,0,1,1,-1,1,-1,1,-1]
def rootC := readRow [0,1,0,0,1,-1,1,1,0,-1]

def roots (z : Nat) : List Sign :=
  if z=8 then [rootA] else if z=9 then [rootB,rootC] else []

def pivots (r z : Nat) : List Nat :=
  (List.range (K r)).filter (fun b => decide (H r<z ∧ z≤b))

theorem pivot_mem {r z b : Nat} :
    b∈pivots r z ↔ H r<z ∧ z≤b ∧ b<K r := by
  simp only [pivots,List.mem_filter,List.mem_range,decide_eq_true_eq]; omega

/-- Only the final choice of z and the row number are input. -/
def trees : Nat → Nat → List Sign
  | 0, _ => []
  | r+1, z =>
    if r+1=4 then roots z else (pivots (r+1) z).flatMap fun b =>
      (trees r (b-(r+1))).map (glue (r+1) z b)

theorem root_check (z : Nat) (f : Sign) (e : f∈roots z) : Fork 4 z f := by
  have ok (x : Nat) (t : Sign)
      (small : ∀ i : Fin 10, -1≤t i ∧ t i≤1) (pin : t 0=0 ∧ t 2=0)
      (w : dw t 10=retained x+weight 10-50 ∧ dc t 10=(x:Int)-3) :
      Fork 4 x t := ⟨⟨fun i u => small ⟨i,u⟩,pin⟩,w⟩
  unfold roots at e
  split at e
  · next a =>
      simp at e; subst z; subst f
      apply ok <;> decide +kernel
  split at e
  · next a =>
      subst z
      simp at e; rcases e with rfl|rfl <;> apply ok <;> decide +kernel
  contradiction

def tinyFits (r z : Nat) :=
  (tinyFork r z).all (fun x => decide (x∈(trees r z).map (fun f => word f (K r))))

set_option maxHeartbeats 4000000 in
theorem root_cases :
    (∀ l : Fin 4, tinyFits 4 (6+l.val)=true) ∧
    (∀ l : Fin 5, tinyFits 5 (10+l.val)=true) := by
  decide +kernel

theorem tree_bottom {r z : Nat} {f : Sign} (hr : r=4 ∨ r=5) (l : H r≤z) (h : z<K r)
    (a : Fork r z f) : word f (K r)∈(trees r z).map (fun u => word u (K r)) := by
  have ok : tinyFits r z=true := by
    rcases hr with rfl|rfl
    · change 6≤z at l
      change z<10 at h
      have t := root_cases.1 ⟨z-6,by omega⟩
      change tinyFits 4 (6+(z-6))=true at t
      rwa [Nat.add_sub_of_le l] at t
    · change 10≤z at l
      change z<15 at h
      have t := root_cases.2 ⟨z-10,by omega⟩
      change tinyFits 5 (10+(z-10))=true at t
      rwa [Nat.add_sub_of_le l] at t
  unfold tinyFits at ok
  exact of_decide_eq_true (List.all_eq_true.mp ok _ (tiny_fork a))

#print axioms pivot_mem
#print axioms root_check
#print axioms root_cases
#print axioms tree_bottom
end CGGap
