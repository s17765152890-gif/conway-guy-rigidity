import MaskPilot
namespace SevenProof.SerialCore277
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 550, 570, 587, 590, 592, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000040000400025400000000000000000000000000000040000000000000000000000000000000000004000000000000000000000000000020000200012a0000000000000000010000100009502095004bd5000000000000000000010000100009500000000000000000000000001000010000950000000000000000008000080004a8104a8025ea800000000000400025408254092f54baf5417bf500000000040000400025408254012f540000000000000040000400025400254012f5400000000000200012a0412a0497aa5d7aa0bdfa8000001002095024bd52ebd52fffd7fefd457ff5000100009502095024bd52ebd505efd400000000100009500095004bd504bd505efd400000080104a8125ea975ea97ffebff7ea2bffa800082544baf54bfff5ffbf5fffff7fffd457ef408254092f54baf54bfff5ffbf515ffd40004000254012f5412f5417ff517bf515ffd4000412a25d7aa5fffaffdfafffffbfffea2bf7a0412ebdd7fefd7fffffffffdffffffffbd075fd12ebd52fffd7fefd7ffffdffff515fbd00095004bd505ffd45ffd45fff557ff515fbd000975eebff7ebfffffffffeffffffffde83afe8975ffbfffffff7fffffffffffffffdffa44bff75ffbf5ffffffffff7fffffffef4157f4012f5417ff517ffd57ffd55fff457ef4157f4012ffdfffffffbffffffff7ffffffeffd225ffbaffdfffffffffffffffffffff7febbff4897fefffffffdffffffffbfffffff7fe9005fd505efd45fff557ffd57ffd15ffd055e9005fd505effffffffdffffffffff5fbff5dffa44bff7fffffffffffffffdfffffffbff5d22feb82f7fffffffeffffffffffafdffaef5d20017bf515ffd55fff457ff457ff4157a401520017bf515ffff7ffffd7effd7ffe957ae917f5c17bffffffff7fffffffffd7effd77ae9040bdfa8affffbffffebf7febfff4abd748a90400057ff515fbd15ffd055e9055e900548000400057ff515fbff5fffa55eba55e920548205efd457fffdfffff5fbff5fffa55eba454820002bffa8afdffafffd2af5d2af4902a4100200000057ef4157a4157a4015200152000100000000057ef4157ae957a4815208152000100015ffd457effd7ffe957ae957a4815208010000002bf7a0abd74abd240a9040a9000080000000000055e900548005480004000040000000000000055e900548205480004000040000000015fbd055eba55e920548205480004000000000002af4802a4102a40002000020000000000000000015200010000100000000000000000000000001520001000010000000000000000000157a4015208152000100001000000000000000000a9000080000800000000000000000000000000004000000000000000000000000000000000000400000000000000000000000000000054800040000400000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4634 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4634 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [43, 54, 56, 60, 71, 73, 74, 76]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [77, 78, 80, 81, 83, 94, 125, 160]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [191, 202, 204, 205, 207, 208, 209, 210]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [211, 212, 213, 214, 215, 217, 225, 227]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [229, 231, 232, 233, 234, 235, 237, 242]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [249, 251, 253, 254, 255, 257, 271, 273]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [275, 277, 279, 293, 295, 297, 299, 313]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [315, 316, 317, 319, 321, 333, 335, 336]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [337, 338, 339, 341, 343, 345, 350, 352]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [353, 355, 356, 357, 358, 359, 360, 361]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [362, 363, 365, 373, 375, 377, 379, 380]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [381, 382, 383, 385, 390, 425, 467, 469]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [476, 487, 489, 493, 504, 506, 507, 509]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [511, 513, 514, 516, 527, 624, 635, 637]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [641, 643, 644, 646, 647, 648, 650, 658]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [660, 664, 665, 666, 667, 668, 670, 675]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [710]
theorem t16 : g16.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16]
#print axioms ok
end SevenProof.SerialCore277
