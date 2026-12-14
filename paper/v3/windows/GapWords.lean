import GapEdge
namespace CGGap
open ConwayGuy BohmanWindow DigitTransfer

/-- A decimal numeral lists digits at positions 0,1,... starting at its units.
Slots 0 and 2 are always skipped. Only the small certificates use this decoder. -/
def digitAt (word i : Nat) : Nat :=
  if i=0 ∨ i=2 then 0 else (word/10^i%10)%3

def totals (word : Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | i+1 =>
    let z := totals word i
    (z.1+digitAt word i*cgU i, z.2+digitAt word i)

theorem decode (word n : Nat) :
    Rep cgU n (totals word n).1 (totals word n).2 := by
  induction n with
  | zero => exact Rep.nil
  | succ i ih =>
    apply Rep.step (d:=digitAt word i) ih
    · unfold digitAt; split <;> omega
    · intro h; simp [digitAt,h]

theorem word_cert (word n : Nat) {m : Nat} {q t : Int} (le : n≤m)
    (hw : ((totals word n).1:Int)=q) (ht : ((totals word n).2:Int)=t) :
    Z m q t := ⟨_,_,pad (decode word n) le,hw,ht⟩

#print axioms word_cert
end CGGap
