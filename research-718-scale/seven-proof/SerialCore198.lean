import MaskPilot
namespace SevenProof.SerialCore198
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 550, 581, 587, 590, 592, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000001000010020950000000000000000000000000000001000000000000000000000000000008000000104a8000000000000000000000000000000800000000000000000000000400004008254082544baf5400000000000000000004000040082540000000000000000020000000412a0400825d7aa000000000000000000020000000412a0000000000000000010020950209512ebd52ebdd7fefd4000000001000010020950209512ebd500000000000000104a810020975ea9512ebff7ea0000000008000000104a800020975ea80000000000000082544baf54baf75ffbf5ffbff7fffd40004008254082544baf54baf75ffbf5000000000400825d7aa544baffdfaf75ffbfffea000000412a0000825d7aa004baffdfa800000000200412ebdd7fefd7fefffffffdffffffffbd0209512ebd52ebdd7fefd7feffdffff5000100209512ebff7ebdd7ffffffeffdfffffde800020975ea8012ebff7ea097feffffa800000104a8975ffbfffffff7fffffffffffffffdffb44baf75ffbf5ffbff7ffff7fffffffef4082544baf75fffffffbfffffffffffffffeffd20004baffdfa825ffbfffea2f7fffff7a0000825d7baffdfffffffffffffffffffff7feffd76dd7feffdffffdffffffffffffffff7fed12ebdd7fefffffffffffffffffffffbff7feba400097feffffa8bdfffffde8affffbff480012ebff7fefffffffffffffffffffffbff5deba45bff7fffffffffffffffdffffdffbff5db75ffbff7ffffffffffffffffffffdffaef5d2080002f7fffff7a2bfffeffd20afdffae900025ffbfffffffffffffffefffffffd77ae91520817bffffffff7ffff7feffd7effd77ae916ffdffffffffffffffff7ffffffeffd748a904000000affffbff482bf7feba400abd74820000bdfffffdffbfffffff5debf7feba4548200400057fffdffbff5fbff5deba55eba4548205effffffffdfffffffbff5fbff5deba41002000000000afdffae9002af5d2080002a410000002bfffeffd77afdffae9152af5d2080100000000057effd77ae957ae915208152080100015ffff7feffd7effd77ae957ae91520800000000000000abd74820000a90400000008000000002bf7feba454abd74820040a9040000000000000055eba4548205482004000040000000015fbff5deba55eba4548205482004000000000000000002a410000000200000000000000000002af5d2080102a4100000002000000000000000001520801000010000000000000000000157ae9152081520801000010000000000000000000000008000000000000000000000000000000a904000000080000000000000000000000000000400000000000000000000000000000054820040000400000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4497 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4497 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [12, 17, 19, 20, 21, 23, 25, 43]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [54, 56, 57, 59, 60, 61, 62, 63]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [64, 65, 66, 67, 68, 69, 70, 71]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [72, 74, 75, 77, 81, 83, 94, 105]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [191, 202, 204, 208, 213, 215, 219, 221]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [222, 224, 225, 226, 228, 231, 242, 308]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [328, 339, 350, 352, 356, 359, 362, 366]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [368, 379, 390, 476, 487, 489, 493, 498]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [500, 504, 506, 507, 509, 511, 512, 513]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [515, 516, 517, 518, 519, 520, 521, 522]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [523, 524, 525, 526, 527, 528, 529, 530]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [531, 533, 538, 562, 567, 569, 571, 573]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [575, 604, 606, 607, 609, 610, 611, 612]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [613, 615, 617, 624, 635, 637, 641, 643]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [644, 646, 647, 648, 649, 650, 651, 652]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [653, 654, 655, 656, 657, 658, 659, 661]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [662, 664, 675]
theorem t16 : g16.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16]
#print axioms ok
end SevenProof.SerialCore198
