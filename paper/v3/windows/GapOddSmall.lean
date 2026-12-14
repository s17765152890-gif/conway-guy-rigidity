import GapOddCut
namespace CGGap
open BohmanWindow ConwayGuy DigitTransfer

def shortTest : Nat → Int → Int → Bool
  | 0, q, t => decide (q=0 ∧ t=0)
  | i+1, q, t =>
    if q < 0 ∨ t < 0 ∨ 2*(mass cgU (i+1):Int)<q ∨ 2*(slots (i+1):Int)<t then false
    else shortTest i q t ||
      (decide (i≠0 ∧ i≠2) &&
      (shortTest i (q-cgU i) (t-1) || shortTest i (q-2*cgU i) (t-2)))

theorem shortTest_complete {n : Nat} {q t : Int} (z : Z n q t) :
    shortTest n q t = true := by
  obtain ⟨q,t,h,rfl,rfl⟩ := z
  induction h with
  | nil => decide
  | @step i a b x r lim skip ih =>
    have ⟨v,c,_,w,t⟩ := reflect (Rep.step r lim skip)
    rw [shortTest,if_neg (by omega)]
    by_cases absent : i=0 ∨ i=2
    · rw [skip absent]
      simp [ih]
    have ok : i≠0 ∧ i≠2 := by omega
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    rcases (show x=0 ∨ x=1 ∨ x=2 by omega) with rfl|rfl|rfl
    · left; simpa using ih
    · right; refine ⟨ok,Or.inl ?_⟩
      rw [Nat.one_mul,Int.natCast_add,Int.add_sub_cancel,Int.natCast_add,Int.natCast_one,
        Int.add_sub_cancel]; exact ih
    · right; refine ⟨ok,Or.inr ?_⟩
      simp only [Int.natCast_add,Int.natCast_mul,show ((2:Nat):Int)=2 by decide,Int.add_sub_cancel]
      exact ih

set_option maxHeartbeats 4000000 in
theorem early_mirror {p : Nat} (lo : 4≤p) (hi : p<8) : ¬Mirror p 1 (-3) := by
  intro h
  have ck := shortTest_complete h
  have no : shortTest (T p) (E (T p)+50*1) ((T p:Int)-3-(-3))=false := by
    rcases (show p=4 ∨ p=5 ∨ p=6 ∨ p=7 by omega) with rfl|rfl|rfl|rfl <;> decide +kernel
  rw [no] at ck
  contradiction

theorem early_minus {δ : Int} : ¬Mirror 4 (-1) δ := by
  rintro ⟨a,b,_,w,_⟩
  change (a:Int)= -21 at w; omega

set_option maxHeartbeats 4000000 in
theorem mirror_eight : Mirror 8 1 (-3) := by
  exact word_cert 1111111222222222221120120000 28 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms shortTest_complete
#print axioms early_mirror
#print axioms early_minus
#print axioms mirror_eight
end CGGap
