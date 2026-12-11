import HeavyBase
namespace SevenProof
open Lower
def pushBit (m y : Nat) := m ||| (m <<< y) ||| (m <<< (y+y))
def testCell (f m t : Nat) (special : Bool) (y : Nat) :=
  (special && decide (y=296)) ||
    decide ((f &&& ((pushBit m y >>> (y+t)) ||| (2^(y+1)-1)))=f)

theorem cached_row {k : List Nat} {x f m t a : Nat} {special : Bool}
    (hf : fresh=f) (hm : differences (x::718::k)=m) (ht : (x::718::k).sum=t)
    (ha : allowed (x::718::k) x=a) (hs : decide (592∈k ∧ x=148)=special)
    (proof : allBits (testCell f m t special) 718 a=true) : row k x=true := by
  unfold row
  rw [ha]
  rw [← proof]
  apply congrArg (fun p => allBits p 718 a)
  funext y
  subst f m t special
  by_cases h : 592∈k <;> by_cases e : x=148 <;> simp [testCell,h,e,denied,forbidden,pushBit,differences]
end SevenProof
