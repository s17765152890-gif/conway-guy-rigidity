import CachedRow
namespace SevenProof
open Lower
/-- Three translates, aligned at the positive half of the signed difference mask. -/
theorem centered (m t y : Nat) (h : y≤t) :
    (pushBit m y >>> (y+t)) = ((m >>> (t+y)) ||| (m >>> t) ||| (m >>> (t-y))) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [pushBit,Nat.testBit_shiftRight,Nat.testBit_or,Nat.testBit_shiftLeft]
  simp [show y≤y+t+i by omega, show y+y≤y+t+i by omega,
    show y+t+i-y=t+i by omega, show y+t+i-(y+y)=t-y+i by omega,
    show t+y+i=y+t+i by omega]

def packedCell (f m t middle : Nat) (special : Bool) (y : Nat) :=
  if y≤t then (special && decide (y=296)) ||
    decide ((f &&& (((m >>> (t+y)) ||| middle ||| (m >>> (t-y))) ||| (2^(y+1)-1)))=f)
  else testCell f m t special y

def packedRow (f d total : Nat) (has : Bool) (x : Nat) :=
  let m := pushBit d x
  let t := x+total
  let middle := m >>> t
  let a := f ^^^ (f &&& (middle ||| (2^(x+1)-1)))
  allBits (packedCell f m t middle (has && decide (x=148))) 718 a

theorem packed_correct (k : List Nat) (x : Nat) :
    row k x = packedRow fresh (differences (718::k)) (718::k).sum (decide (592∈k)) x := by
  unfold row packedRow
  apply congrArg (fun p => allBits p 718 (allowed (x::718::k) x))
  funext y
  change (_ || decide ((fresh &&& ((pushBit (differences (x::718::k)) y >>> (y+(x::718::k).sum)) ||| (2^(y+1)-1)))=fresh)) = packedCell _ _ _ _ _ _
  by_cases h : y≤(x::718::k).sum
  · rw [centered _ _ _ h]
    unfold packedCell
    rw [if_pos (show y≤x+(718::k).sum from h)]
    by_cases e : 592∈k <;> by_cases v : x=148 <;> simp [e,v]
    all_goals rfl
  · unfold packedCell
    rw [if_neg (show ¬y≤x+(718::k).sum from h)]
    by_cases e : 592∈k <;> by_cases v : x=148 <;> simp [testCell,e,v]
    all_goals rfl
#print axioms packed_correct
end SevenProof
