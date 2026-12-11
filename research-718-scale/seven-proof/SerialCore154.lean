import MaskPilot
namespace SevenProof.SerialCore154
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 581, 590, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000010000000001000010020130000000000000000000000000000001000000000000000000080000000008000000100980000000000000000000000000000008000400000000040000400804c000400804c0805c0984dc000000000400000000040000400824c000000020000000402600000040260400804c26e0000000002000000000200010004126201300010020130201702613720170261772617f26e37600010020130001002093020171269b7000010098100201309b90020130bb930261371bb000000100980040010498804e0935db984dc805c0985dc985fc9bddd985fc9b9fddb9ff9bb1dd0805c09a4dc805c49a7dc98dfcdbefd80804c2ee4c0984deeecc0985dcfeedc9b8dd8ee8000804d26e013824d76e617fa6dffeef776617f26e7f66f7fe6eff7ee7ff6eeff7ecffcee9772617f26ff76637f36fff76e7ff7fff74261773fb3726f777fbf726f7f77fbf66ec774bb80026937dbb85fe9b7ffbb9fffbfffbbbfdbb9ff9bb3ffbbfffbbbfffbbfffbbfffba7fcbb9fd9bdffdbffddb9ffdffffdfbbffffeddc9bdfd9ffdd9bffddfffd9bbffdfffd93ba5dc6ec049bedffeee7ffefffeeecfffffffeecfefecffeeedffeefffeeffffefffeefff6ee7fe6ecff6effffffff7eefffeffffeefff6ff7f66ffff6fff66efff7fffe6eefffffb642ee3763ba136fffffbbb3ffff7ffbb37ffb7fffb37f7fb7ffbbffffbfffbbf7fffffffbb7f9bb3ff3bb7ffbbfffbffffbbfffbbffdbbbff9bfbf9bbfffffff9bbbfffbfff3bbffdbec901bb1dd2ee4dfffdffeecdfffddffecddffcdfdec9ddbffffeefdffffdffceddffedffdecdfcee9ff2efffeefffeefffeeefffeeffe6ecffceedfeeefffefffceefff6cbfd0eedf64b2000ee9771bb37eff77f7b277eff777b2766fe77432177fff7ff3b77ffb67f63377fb27f432774bb9ff9bf7fbbb7ff3bf7fbb3ff7b37f3b27f433777bbffdb2ff433b75920e403b259008000bb8dd8ec9dbbf9dd0c819bbbd90c8193ba190080dfbed9fd8c9df2c91d009d92c81d0085dc6ecffceddfcec9fd0cdddec9fd0c9dd0c81d009d90cedd64839008c904001000c8040000006ec76432064ee86402004ec864020040c804000076cb2474020648200400064020040003763b27f4327743207402764320740206402004000640232410004000200000000020000000003b2190080103201000000320100000002000000019208010000100000000010000000001d90c81d0081900801000190080100001000000000100008000000000000000000000000000000c804000000080000000008000000000000000000400000000000000000000000000000064020040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4421 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4421 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [2, 5, 6, 7, 11, 15, 17, 18]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [19, 20, 22, 23, 26, 29, 51, 55]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [59, 62, 63, 82, 95, 99, 102, 103]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [106, 119, 122, 139, 142, 143, 146, 154]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [163, 166, 179, 183, 203, 219, 223, 230]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [263, 267, 270, 279, 280, 283, 287, 290]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [291, 302, 303, 307, 311, 314, 327, 331]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [347, 367, 371, 387, 391, 404, 407, 411]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [415, 427, 428, 431, 439, 447, 448, 451]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [455, 487, 488, 491, 495, 499, 515, 530]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [531, 535, 539, 552, 555, 561, 564, 565]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [567, 568, 571, 572, 573, 574, 575, 576]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [579, 583, 586, 588, 596, 598, 599, 601]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [605, 609, 610, 612, 613, 616, 632, 645]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [649, 652, 653, 656, 672, 676, 689, 692]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [693, 696, 700, 712, 713, 716]
theorem t15 : g15.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15]
#print axioms ok
end SevenProof.SerialCore154
