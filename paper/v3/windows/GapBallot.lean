import GapCountLaw
namespace CGGap

/-- Ordinary binomial coefficients with zero outside Pascal's triangle.
Only the minimal precompiled mathlib installation is needed. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n k + binom n (k+1)

theorem binom_diag (n : Nat) : binom n n=1 ∧ ∀ k, n<k → binom n k=0 := by
  induction n with
  | zero =>
    refine ⟨rfl,?_⟩
    rintro (_|k) h
    · omega
    · rfl
  | succ n ih =>
    constructor
    · rw [binom,ih.1,ih.2 _ (by omega),Nat.add_zero]
    rintro (_|k) h
    · omega
    rw [binom,ih.2 _ (by omega),ih.2 _ (by omega)]

/-- Signed difference for a walk from root height h to column i.
Both binomial terms satisfy the same Pascal recurrence in the interior. -/
def ballot (h t i : Nat) : Int :=
  if h≤i then
    (binom (t+(i-h)) t:Int) - (if 5≤i then (binom (t+(i-h)) (i-5):Int) else 0)
  else 0

theorem ballot_next {h : Nat} (lh : 1≤h) (hh : h≤2) (t i : Nat) :
    ballot h (t+1) (i+1)=ballot h (t+1) i+ballot h t (i+1) := by
  unfold ballot
  by_cases a : i+1<h
  · rw [if_neg (by omega : ¬h≤i+1),if_neg (by omega : ¬h≤i),if_neg (by omega : ¬h≤i+1)]
    rfl
  by_cases b : i+1=h
  · subst h
    simp only [Nat.le_refl,if_true,if_neg (by omega : ¬i+1≤i),if_neg (by omega : ¬5≤i+1),
      Nat.sub_self,Nat.add_zero,(binom_diag _).1,Int.zero_add]
  have u : h≤i := by omega
  have v : h≤i+1 := by omega
  rw [if_pos v,if_pos u,if_pos v,show t+1+(i+1-h)=t+(i+1-h)+1 by omega,binom,
    show t+1+(i-h)=t+(i+1-h) by omega]
  by_cases k : 5≤i
  · rw [if_pos (by omega : 5≤i+1),if_pos k,if_pos (by omega : 5≤i+1),
      show i+1-5=i-5+1 by omega,binom.eq_3]
    omega
  by_cases r : 5≤i+1
  · rw [if_pos r,if_neg k,if_pos r,show i+1-5=0 by omega]
    simp only [binom.eq_1]; omega
  rw [if_neg r,if_neg k,if_neg r]; omega

theorem ballot_boundary {h : Nat} (hh : h≤2) (t : Nat) :
    ballot h t (t+5)=0 := by
  unfold ballot
  rw [if_pos (by omega : h≤t+5),if_pos (by omega : 5≤t+5),Nat.add_sub_cancel,Int.sub_self]

def reflCount (t c : Nat) : Int :=
  (binom (2*t+c) t:Int) - (if 2≤t then (binom (2*t+c) (t-2):Int) else 0)

theorem ballot_end {h : Nat} (lh : 1≤h) (hh : h≤2) (t : Nat) :
    ballot h t (t+4)=reflCount t (3-h) := by
  have last : ballot h t (t+4)=ballot h t (t+3) := by
    cases t with
    | zero => rcases (show h=1 ∨ h=2 by omega) with rfl|rfl <;> decide
    | succ t =>
      rw [ballot_next lh hh t (t+1+3),show t+1+3+1=t+5 by omega,
        ballot_boundary hh,Int.add_zero]
  rw [last,ballot,if_pos (by omega : h≤t+3),reflCount,show t+(t+3-h)=2*t+(3-h) by omega,
    show t+3-5=t-2 by omega]
  split <;> split <;> omega

#print axioms binom_diag
#print axioms ballot_next
#print axioms ballot_boundary
#print axioms ballot_end
end CGGap
