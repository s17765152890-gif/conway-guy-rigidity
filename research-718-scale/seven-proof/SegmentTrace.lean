import Rows
namespace SevenProof
def segment : Nat → Nat → Option (List Nat × Nat)
  | 0,m => some ([],m)
  | n+1,m => if m=0 then none else
    let i := firstBit m
    (segment n (m ^^^ 2^i)).map (fun q => (i::q.1,q.2))

theorem trace_glue {n m fuel r : Nat} {xs ys : List Nat}
    (hs : segment n m=some (xs,r)) (ht : trace fuel r=some ys) :
    trace (fuel+n) m=some (xs++ys) := by
  induction n generalizing m xs with
  | zero =>
    simp [segment] at hs
    obtain ⟨rfl,rfl⟩ := hs
    simpa using ht
  | succ n ih =>
    by_cases e : m=0
    · simp [segment,e] at hs
    · cases h : segment n (m ^^^ 2^(firstBit m)) with
      | none => simp [segment,e,h] at hs
      | some q =>
        rcases q with ⟨tail,last⟩
        simp [segment,e,h] at hs
        obtain ⟨rfl,rfl⟩ := hs
        simp only [Nat.add_succ,trace,if_neg e,ih h,Option.map_some,List.cons_append]
        exact congrArg (Option.map (fun l : List Nat => firstBit m :: l)) (ih h)
end SevenProof
