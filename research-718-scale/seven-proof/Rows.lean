import Reduction
namespace SevenProof
open Lower

def firstBit (m : Nat) := idx [512,256,128,64,32,16,8,4,2,1] (m ^^^ (m &&& (m-1)))

def trace : Nat → Nat → Option (List Nat)
| 0,m => if m=0 then some [] else none
| n+1,m => if m=0 then some [] else
    let i := firstBit m
    (trace n (m ^^^ 2^i)).map (i::·)

theorem trace_all (p : Nat → Bool) (n m : Nat) (xs : List Nat)
    (h : trace n m=some xs) : allBits p n m=xs.all p := by
  induction n generalizing m xs with
  | zero =>
    by_cases e : m=0 <;> simp_all [trace,allBits]
  | succ n ih =>
    by_cases e : m=0
    · simp_all [trace,allBits]
    · cases r : trace n (m ^^^ 2^(firstBit m)) with
      | none => simp [trace,e,r] at h
      | some ys =>
        simp [trace,e,r] at h
        subst xs
        simp only [allBits,if_neg e,List.all_cons]
        exact congrArg (fun v => p (firstBit m) && v) (ih _ _ r)

def row (k : List Nat) (x : Nat) :=
  allBits (fun y => decide (592∈k ∧ x=148 ∧ y=296) ||
    decide ((fresh &&& denied (y::x::718::k) y)=fresh)) 718 (allowed (x::718::k) x)

theorem check_rows {k xs : List Nat} (ht : trace 718 (allowed (718::k) 0)=some xs)
    (hr : xs.all (row k)=true) : check k=true := by
  change ((forbidden k).testBit 718 || allBits (row k) 718 (allowed (718::k) 0))=true
  simp [trace_all _ _ _ _ ht,hr]

#print axioms check_rows
end SevenProof
