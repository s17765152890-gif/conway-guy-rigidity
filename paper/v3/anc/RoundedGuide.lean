import Theorem1
namespace BohmanAudit
open BohmanWindow

private theorem odd_square (n : Nat) : (2*n+1)^2=4*(n*(n+1))+1 := by
  have h : (2*n)*(2*n)=4*(n*n) := by
    rw [show 4=2*2 by decide]; ac_rfl
  simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,h]
  omega

/-- Squared open half-integer bounds for the nearest integer to sqrt(2(i-1)). -/
def NearestGuide (i k : Nat) : Prop :=
  (k=0 ∨ (2*k-1)^2 < 8*(i-1)) ∧ 8*(i-1) < (2*k+1)^2

theorem nearest_guide_iff {i : Nat} (hi : 1≤i) (k : Nat) :
    NearestGuide i k ↔ b i=k := by
  cases k with
  | zero =>
    by_cases e : i=1
    · subst i; unfold NearestGuide; decide
    · have := bounds (show 2≤i by omega)
      simp [NearestGuide]; omega
  | succ k =>
    rw [triangular_block (by omega)]
    have odd := odd_square k
    have next := odd_square (k+1)
    simp only [NearestGuide,Nat.succ_ne_zero,false_or,Nat.succ_sub_one,T]
    rw [show 2*(k+1)-1=2*k+1 by omega,odd,next]
    omega

/-- q is the integer square root of 8(i-1), specified by its two consecutive squares. -/
theorem rounded_floor_root {i q : Nat} (hi : 1≤i)
    (lo : q^2≤8*(i-1)) (up : 8*(i-1)<(q+1)^2) : b i=(q+1)/2 := by
  let k:=b i
  have h := (nearest_guide_iff hi k).mpr rfl
  obtain ⟨lower,upper⟩ := h
  have upperQ : q<2*k+1 := by
    apply Decidable.byContradiction
    intro e
    have le : 2*k+1≤q := by omega
    have sq := Nat.mul_le_mul le le
    simp only [Nat.pow_two] at lo upper
    omega
  have lowerQ : 2*k≤q+1 := by
    rcases lower with e|e
    · omega
    · apply Decidable.byContradiction
      intro bad
      have le : q+1≤2*k-1 := by omega
      have sq := Nat.mul_le_mul le le
      simp only [Nat.pow_two] at up e
      omega
  change k=(q+1)/2
  omega

#print axioms nearest_guide_iff
#print axioms rounded_floor_root
#print axioms BohmanAudit.theorem1
end BohmanAudit
