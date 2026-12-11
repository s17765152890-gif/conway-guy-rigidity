import MaskPilot
namespace SevenProof.SerialCore193
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 550, 570, 587, 590, 592, 594]
def d : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000004000040002540000000000000000000000000000004000000000000000000000000000020000200012a00000000000000000000000000000020000000000000000000000010000100009500095004bd500000000000000000001000010000950000000000000000008000080004a8104a8025ea800000000000000000008000080004a800000000000000000400025400254092f5412f5417bf500000000040000400025400254012f5400000000000200012a0412a0497aa5d7aa0bdfa80000000020000200012a0012a0097aa000000000001000095024bd524bd52fffd45efd457ff5000100009500095004bd504bd505efd400000080104a8125ea975ea97ffebff7ea2bffa800080004a8004a8025ea825ea82f7ea0000004008254092f54bfff5bfff5ffffd55ffd457ef400254012f5412f5417ff517bf515ffd4000412a25d7aa5fffaffdfafffffbfffea2bf7a0012a0097aa097aa0bffa8bdfa8affea000209512ebd52fffd7ffff7ffffdffffd15fbd055fd004bd505ffd45ffd45fff557ff515fbd000975eebff7ebfffffffffeffffffffde82afe8025ea82ffea2f7ea2fffaabffa8afde8004baf75ffbf5ffffffffff7fffffffff4157f4017f5417ff517ffd57ffd55fff457ef4157f4012ffdffffffffffffffff7ffffffeffd200bfaa0bdfa8bffeaaffeaafffa2bf7a0abfa0097fefffffffdffffffffffffffff7fe9005fd505efd45fff557ffd57ffd15ffd055fd005fd505fffffffffdffffffffff5fbff5deba4002f7ea2bffaabffe8afde8affe82af4802fea82f7fffffffeffffffffffafdffaef5d20017bf515ffd55fff457ff457ff4157a4017f5417bf517ffff7ffffdffffd7ffe957ae915208000affea2bf7a2bffa0abd20abd200a9000bdfa8affffbffffebf7febfff4abd748a90400057ff515fbd15ffd055e9055e900548005efd457ff557ffff5fffb5fffa55e9205482004000000afde82af482af4802a4002a400020002bffa8afdffafffd2af5d2af4902a4100200000057ef4157a4157a4015200152000100015ffd457ef457ffe957a4957a481520001000000000000abd200a9000a90000800008000000002bf7a0abd74abd240a9040a9000080000000000055e900548005480004000040000000015fbd055e9055e920548005480004000000000000000002a400020000200000000000000000002af4802a4102a4000200002000000000000000001520001000010000000000000000000157a40152001520001000010000000000000000000000008000000000000000000000000000000a900008000080000000000000000000000000000400000000000000000000000000000054800040000400000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4486 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4486 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [6, 8, 10, 12, 14, 28, 30, 31]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [32, 34, 36, 43, 48, 50, 51, 52]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [53, 54, 56, 58, 60, 68, 70, 71]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [72, 73, 74, 75, 76, 77, 78, 80]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [81, 83, 94, 125, 191, 202, 204, 205]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [207, 208, 209, 210, 211, 212, 213, 214]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [215, 217, 225, 227, 229, 231, 232, 233]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [234, 235, 237, 242, 249, 251, 253, 254]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [255, 257, 271, 273, 275, 277, 279, 293]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [295, 297, 299, 313, 315, 316, 317, 319]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [321, 333, 335, 336, 337, 338, 339, 341]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [343, 345, 353, 355, 356, 357, 358, 359]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [360, 361, 362, 363, 365, 373, 375, 377]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [379, 380, 381, 382, 383, 385, 425, 467]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [469, 476, 487, 489, 493, 498, 500, 504]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [506, 507, 509, 511, 512, 513, 514, 515]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [516, 517, 518, 519, 520, 522, 527, 534]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [536, 538, 539, 540, 542, 544, 556, 558]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [560, 562, 564, 578, 580, 582, 584, 586]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [598, 600, 601, 602, 604, 606, 618, 620]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [621, 622, 623, 624, 626, 628, 630, 635]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [637, 638, 640, 641, 642, 643, 644, 645]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [646, 647, 648, 650, 658, 660, 662, 664]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [665, 666, 667, 668, 670, 675, 710]
theorem t23 : g23.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23]
#print axioms ok
end SevenProof.SerialCore193
