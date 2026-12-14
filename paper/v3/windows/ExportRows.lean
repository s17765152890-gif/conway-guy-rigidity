import GapSharpClasses
namespace CGGap
open JungPersistence

/-- A lossless printable row, in increasing order, including pinned indices.
Digit 0 means -1, 1 means 0 and 2 means +1. -/
def characters (f : Sign) (n : Nat) : String :=
  String.mk ((List.range n).map fun i =>
    if f i=0 then '1' else if f i=1 then '2' else if f i= -1 then '0' else '?')

def exportRows : IO Unit := do
  for m in [1,2,3,4,5,6,7,8] do
    for f in startList m do
      IO.println s!"{m} {characters f (N m)}"

#eval exportRows
end CGGap
