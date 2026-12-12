import FixedTotal
import Coverage
namespace JungMinimum
open FixedTotal FixedTotal.Jung13 Lower
set_option maxRecDepth 16000
set_option exponentiation.threshold 6000

def core (a b : Nat) := (Jung13.seed.erase a).erase b

def marks : List Nat → Nat
| [] => 0
| x::xs => 2^x ||| marks xs
private theorem marked (xs : List Nat) (x : Nat) : (marks xs).testBit x=true ↔ x∈xs := by
  induction xs with
  | nil => simp [marks]
  | cons a l ih =>
    simp only [marks,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def full := 2^2567-1
def gaps (m : Nat) := full ^^^ (full &&& m)
def covers (m a b x : Nat) := decide ((full &&& covered m a b x)=full)

theorem certify {k xs : List Nat} {a b : Nat}
    (table : marks xs=gaps (forbidden k)) (rows : xs.all (covers (forbidden k) a b)=true)
    {x y : Nat} (lt : x<y) (cap : y≤2566) (ds : (sums (y::x::k)).Nodup) :
    x=a ∧ y=b := by
  obtain ⟨fx,fy,fd,fs⟩ := fourTests lt ds
  have low (j : Nat) (hj : j<2567) : full.testBit j=true := by
    simp only [full,Nat.testBit_two_pow_sub_one,hj,decide_true]
  have hx : x∈xs := (marked xs x).mp (by
    rw [table]; simp [gaps,Nat.testBit_xor,Nat.testBit_and,fx,low x (by omega)])
  have eq := of_decide_eq_true (List.all_eq_true.mp rows x hx)
  have bit := congrArg (fun n : Nat => n.testBit y) eq
  change (full &&& covered (forbidden k) a b x).testBit y=full.testBit y at bit
  simp only [Nat.testBit_and,low y (by omega),Bool.true_and,covered,Nat.testBit_or,
    Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    show ¬y<x+1 by omega,decide_false,fy,fd,fs,Bool.false_or,Bool.and_false] at bit
  split at bit
  next e => exact ⟨e,(of_decide_eq_true (Nat.testBit_two_pow ▸ bit)).symm⟩
  next => simp at bit

def CoreOK (a b : Nat) : Prop := ∀ {x y : Nat}, x<y → y≤2566 →
    (sums (y::x::core a b)).Nodup → x=a ∧ y=b
end JungMinimum