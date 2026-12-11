import Scale

namespace SixSlots
open Resonance Class718 Lower

def full : Nat := 2^719-1
def holes (m : Nat) := full ^^^ (full &&& m)
def deny (m x : Nat) := (2^(x+1)-1) ||| (m <<< x) ||| (m >>> x)

def check (a : Nat) (b : Bool) (d : Nat) :=
  let l := triple b d (K.erase a)
  let m := forbidden l
  let h := holes m
  decide (d=148) || !(works l) ||
    (List.range 719).all (fun x => !h.testBit x || decide ((h &&& deny m x) = h))

set_option maxRecDepth 10000
set_option exponentiation.threshold 10000
set_option maxHeartbeats 8000000

def checkA (a : Nat) := [false,true].all (fun b => (List.range 180).all (check a b))

private theorem r510 : checkA 510 = true := by decide
private theorem r550 : checkA 550 = true := by decide
private theorem r587 : checkA 587 = true := by decide
private theorem r590 : checkA 590 = true := by decide
private theorem r593 : checkA 593 = true := by decide
private theorem r594 : checkA 594 = true := by decide
private theorem r718 : checkA 718 = true := by decide

private theorem allA : K.all checkA = true := by
  simp only [K,List.all_cons,List.all_nil,Bool.true_and,r510,r550,r587,r590,r593,r594,r718]

/-- Two arbitrary completing slots restore scale rigidity after deleting any one core element. -/
theorem restored {a d x y : Nat} (b : Bool) (ha : a∈K) (hd : 4*d≤718)
    (xy : x<y) (cap : y≤718)
    (ssd : (sums (y::x::triple b d (K.erase a))).Nodup) : d=148 := by
  by_cases hn : d=148
  · exact hn
  exfalso
  have hb : b∈[false,true] := by cases b <;> simp
  have row := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp allA a ha) b hb)
    d (List.mem_range.mpr (by omega))
  let l := triple b d (K.erase a)
  have hw : works l = true := works_complete (List.pairwise_append.mp (List.pairwise_append.mp ssd).1).1
  change (decide (d=148) || !(works l) || _) = true at row
  simp only [hn,decide_false,hw,Bool.not_true,Bool.false_or] at row
  obtain ⟨fx,fy,fd,fs⟩ := fourTests xy ssd
  have hole {j : Nat} (hj : j≤718) (f : (forbidden l).testBit j=false) :
      (holes (forbidden l)).testBit j=true := by
    have bj : j<719 := by omega
    simp only [holes,full,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
      bj,decide_true,f]; rfl
  have hx := hole (j:=x) (by omega) fx
  have v := List.all_eq_true.mp row x (List.mem_range.mpr (by omega))
  change (!(holes (forbidden l)).testBit x || decide ((holes (forbidden l) &&& deny (forbidden l) x) = holes (forbidden l))) = true at v
  simp only [hx,Bool.not_true,Bool.false_or,decide_eq_true_eq] at v
  have rowX := v
  have atY := congrArg (fun m : Nat => m.testBit y) rowX
  have low : ¬y<x+1 := by omega
  have hy := hole cap fy
  change (forbidden l).testBit (y-x)=false at fd
  change (forbidden l).testBit (x+y)=false at fs
  simp only [Nat.testBit_and,hy,Bool.true_and,deny,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,low,decide_false,fd,fs,
    Bool.and_false,Bool.false_or] at atY
  cases atY

#print axioms restored
end SixSlots
