import GapReserve
namespace CGGap
open ConwayGuy BohmanWindow DigitTransfer

theorem low8_base {l : Nat} {s : Int} (hl : l<5) (hs : s=1 ∨ s= -1) :
    Core 5 l s (-8) := by
  have casesL : l=0 ∨ l=1 ∨ l=2 ∨ l=3 ∨ l=4 := by omega
  rcases hs with rfl|rfl <;> rcases casesL with rfl|rfl|rfl|rfl|rfl
  · exact word_cert 111211120010000 15 (by decide) (by decide) (by decide)
  · exact word_cert 111221120010000 15 (by decide) (by decide) (by decide)
  · exact word_cert 112121121010000 15 (by decide) (by decide) (by decide)
  · exact word_cert 121121211011000 15 (by decide) (by decide) (by decide)
  · exact word_cert 211122111021000 15 (by decide) (by decide) (by decide)
  · exact word_cert 112012110020000 15 (by decide) (by decide) (by decide)
  · exact word_cert 112022110020000 15 (by decide) (by decide) (by decide)
  · exact word_cert 112122110020000 15 (by decide) (by decide) (by decide)
  · exact word_cert 121122120020000 15 (by decide) (by decide) (by decide)
  · exact word_cert 211122220020000 15 (by decide) (by decide) (by decide)

theorem low8_core {k l : Nat} {s : Int} (hk : 5≤k) (hl : l<k)
    (hs : s=1 ∨ s= -1) : Core k l s (-8) := by
  induction hk generalizing l with
  | refl => exact low8_base hl hs
  | @step k hk ih =>
    change 5≤k at hk
    change l<k+1 at hl
    cases l with
    | zero => exact core_stay (by omega : 3≤k) (ih (by omega : 0<k))
    | succ l => exact core_right (by omega : 3≤k) (by omega : l≤k-1) (ih (by omega : l<k))

theorem low8 {k l : Nat} {s : Int} (hk : 5≤k) (hl : l≤k+1)
    (hs : s=1 ∨ s= -1) : Spectrum k l s (-8) := by
  by_cases le : l<k
  · exact Core.spectrum (low8_core hk le hs)
  · exact low8_edge hk (by omega) hl hs

def lowerEdge (k l : Nat) (s : Int) : Int :=
  if l<k ∨ (k=5 ∧ s=1) then -6 else -8

/-- The two edges adjacent to the forbidden even offsets. -/
theorem sharp_gap {k l : Nat} {s : Int} (hk : 5≤k) (hl : l≤k+1)
    (hs : s=1 ∨ s= -1) :
    Spectrum k l s (lowerEdge k l s) ∧
    (∀ δ : Int, (∃ z : Int, δ=2*z) → Spectrum k l s δ →
      δ≤lowerEdge k l s ∨ (6≤δ ∧ l+7≤k)) ∧
    (Spectrum k l s 6 ↔ l+7≤k) := by
  refine ⟨?_,?_,six_iff hk hl hs⟩
  · unfold lowerEdge
    split
    · exact (low6_iff hk hl hs).mpr (by assumption)
    · exact low8 hk hl hs
  · intro δ even hit
    rcases parity_dichotomy hk hl hs even hit with low|high
    · left; unfold lowerEdge
      split
      · exact low
      · have ne : δ≠ -6 := by
          intro eq; rw [eq] at hit
          have := (low6_iff hk hl hs).mp hit
          contradiction
        obtain ⟨z,e⟩ := even
        omega
    · exact Or.inr high

/-- Plain j-indexing, matching the scalar problem in CNotes. -/
def OffsetAt (j : Nat) (s δ : Int) : Prop :=
  Z (cgP j) (E j-cgU (cgP j+1)-50*s) ((j:Int)-4+δ)

theorem indexed {k l : Nat} {s δ : Int} (hk : 2≤k) (hl : l≤k+1) :
    OffsetAt (T (k+1)+2+l) s δ ↔ Spectrum k l s δ := by
  have a := tri_step k
  unfold OffsetAt Spectrum
  rw [guide_block k l hl,block_identity hk hl]
  have c : ((T (k+1)+2+l:Nat):Int)-4=(T k:Int)+l+k-1 := by omega
  rw [c,show E (T k+l+1)+(cgU (T k+l+1):Int)+triangleMass k-1-cgU (T k+l+1)=
    E (T k+l+1)+triangleMass k-1 by omega]

theorem j_index {j : Nat} (hj : 23≤j) :
    5≤b j-2 ∧ cgP j-T (b j-2)≤b j-2+1 ∧
    j=T (b j-2+1)+2+(cgP j-T (b j-2)) := by
  have r : 7≤b j := by
    have u := cgR_mono (by decide : 2≤23) hj
    change 8≤cgR j at u
    unfold b; rw [if_neg (by omega : ¬j<2)]; omega
  have bt := (triangular_block (by omega : 1≤b j) (i:=j)).mp rfl
  let k := b j-2
  have a : b j=k+2 := by unfold k; omega
  have d := tri_step k
  have e := tri_step (k+1)
  rw [show b j-1=k+1 by omega, show b j=k+1+1 by omega] at bt
  have p : cgP j=j-(b j+1) := by
    have := cgR_ge_two (show 2≤j by omega)
    unfold cgP b; rw [if_neg (by omega : ¬j<2)]; omega
  change 5≤k ∧ cgP j-T k≤k+1 ∧ j=T (k+1)+2+(cgP j-T k)
  omega

theorem sharp_gap_at {j : Nat} {s : Int} (hj : 23≤j) (hs : s=1 ∨ s= -1) :
    let k := b j-2
    let l := cgP j-T k
    OffsetAt j s (lowerEdge k l s) ∧
    (∀ δ : Int, (∃ z : Int, δ=2*z) → OffsetAt j s δ →
      δ≤lowerEdge k l s ∨ (6≤δ ∧ l+7≤k)) ∧
    (OffsetAt j s 6 ↔ l+7≤k) := by
  obtain ⟨hk,hl,form⟩ := j_index hj
  have eq (δ : Int) : OffsetAt j s δ ↔ Spectrum (b j-2) (cgP j-T (b j-2)) s δ := by
    conv => lhs; rw [form]
    exact indexed (by omega) hl
  simp only [eq]
  exact sharp_gap hk hl hs

#print axioms low8
#print axioms sharp_gap
#print axioms j_index
#print axioms sharp_gap_at
end CGGap
