import SixthBias
namespace Sixth
open Early GapRollback JungPersistence JungEntry ConwayGuy
def Excluded (j : Nat) (b v : Int) : Prop :=
  ∀ f, Admissible j f → moment f unitWeight j = b → moment f weight j ≠ v

theorem smallBias {j : Nat} {f : Sign} (a : Small j f) :
    -(j:Int) ≤ moment f unitWeight j ∧ moment f unitWeight j ≤ j := by
  induction j with
  | zero => simp [moment]
  | succ j ih =>
    have := ih (fun i hi => a i (by omega))
    have e := a j (by omega)
    rw [moment,unitWeight,Int.mul_one]
    omega

theorem outside {j : Nat} {s : Int} (h : pool j=s) (b v : Int)
    (bad : decide (b < -(j:Int) ∨ j < b ∨ v < -s ∨ s < v) = true) : Excluded j b v := by
  intro f a eb ev
  have neg : Small j (fun i => -f i) := by
    intro i hi
    have := a.1 i hi
    dsimp; omega
  have bot := (cap neg).1
  rw [negMoment] at bot
  have top := (cap a.1).1
  have := smallBias a.1
  have := of_decide_eq_true bad
  omega

theorem peel {j : Nat} {w : Int} (hw : weight j=w) (b v : Int)
    (l : Excluded j (b+1) (v+w)) (z : Excluded j b v)
    (r : Excluded j (b-1) (v-w)) : Excluded (j+1) b v := by
  intro f a eb ev
  have p : Admissible j f := ⟨fun i hi => a.1 i (by omega), a.2⟩
  have t := a.1 j (by omega)
  rw [moment,unitWeight,Int.mul_one] at eb
  rw [moment,hw] at ev
  rcases (show f j = -1 ∨ f j = 0 ∨ f j = 1 by omega) with h|h|h
  · rw [h,Int.neg_mul,Int.one_mul] at ev
    exact l f p (by omega) (by omega)
  · rw [h,Int.zero_mul] at ev
    exact z f p (by omega) (by omega)
  · rw [h,Int.one_mul] at ev
    exact r f p (by omega) (by omega)

theorem skipIndex {j : Nat} (e : j=0 ∨ j=2) {b v : Int}
    (z : Excluded j b v) : Excluded (j+1) b v := by
  intro f a eb ev
  have h : f j=0 := by rcases e with rfl|rfl; exact a.2.1; exact a.2.2
  rw [moment,h,Int.zero_mul,Int.add_zero] at eb ev
  exact z f ⟨fun i hi => a.1 i (by omega), a.2⟩ eb ev

#print axioms outside
#print axioms peel
end Sixth

