import Mathlib.Data.Nat.Notation

def sums : List ℕ → List ℕ
  | [] => [0]
  | x :: xs =>
    let s := sums xs
    s ++ s.map (· + x)

theorem knownGood : (sums [3, 5, 6, 7]).Nodup := by decide
theorem knownCollision : ¬ (sums [1, 2, 3]).Nodup := by decide

#print axioms knownGood
#print axioms knownCollision
#eval ((sums [3, 5, 6, 7]).length, decide (sums [1, 2, 3]).Nodup)

