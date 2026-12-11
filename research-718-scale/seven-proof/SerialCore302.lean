import MaskPilot
namespace SevenProof.SerialCore302
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 550, 570, 581, 590, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000040000400804c00000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000010000000001000010020130001002013020170261370000000001000000000100001002013000000000000000000000000000000100000000000000000000000000000000040000400804c000400804c0805c0984dc805c0985dc985fc9b8dd8000400804c000400804c0805c0984dc000000000400000000040000400804c0000000000000000000001000010020130201702613720170261772617f26f776617f26f7f76e7fe6ec774201702613720170261772617f26e37600010020130001002013020170261370000000000000000400804c0805c0985dc985fc9bddd985fc9bdfd9bdff9bffddb9ffdbbffdfb3ff3ba5dc985fc9bddd985fc9bdfddb9ff9bb1dd0805c0984dc805c0985dc985fc9b8dd800000000010020170261772617f26f7f66f7fe6fff66e7fe6ffff6efffeefff7eefffeefffee9ff2ef7f66f7fe6fff76e7ff6efff7ecffcee9772617f26f776617f26f7f66e7fe6ec7640000000805c0985fc9bdfd9b9ff9bfff9bbfffbbff9bb3ffbbffffbbfffbbfffbbfffbbffdbb9ff9bfffdbbfffbbffdfbbfffbbfffba7fcbbdfd9bdff9bffd9b9ff9bbff9bb3ff3b21900000402617f26e7fe6effe6ecffeefffeecfffecffceedffeefffeefffeefffeeffffeeffe6ecffeeffffeefffeefffeefffeefff6ee7fe6fffe6efffeeffe6ecffeecffcec9fd0c80400001309b9ff9bb3ffbb3ff3b37ffb3ff7b37f7ba7fcbbfffbbfffbbf7ffbbfffbb7fffb3ff3bb7ffbbfffbbfffbbfffbbffffbbff9bb3ffbbfffbb3fffb3ff3b37f7b27f4320740200000004dc6ecffcecdfdec9fd0cdddec9fd0c9dd2ee7fe6fdffeedffceddffecffdecdfdee9ff2efffeefffeefdffeefffeedfffecffcecdffecffdecdfdec9fd0c9dd0c81d0080100000000003763b27f432774320740276432074021771bb3ff3b77f7b27f433777b27f432774bb9ff9bf7ffbb7ff3b77ffb3ff7b37f7b27f433777b27f4327743207402064020040000000000000001d90c81d008190080100019008010000dd8ec9fd0c9dd0c81d009d90c81d0085dc6ecffceddfdec9fd0cdddec9fd0c9dd0c81d009d90c81d0081900801000010000000000000000000000640200400004000000000400000000076432074020640200400064020040003763b27f432774320740276432074020640200400064020040000400000000000000000000000000000000100000000000000000000000000000019008010000100000000010000000001d90c81d00819008010001900801000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000064020040000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4706 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4706 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [2, 5, 6, 18, 22, 42, 46, 62]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [66, 82, 86, 102, 106, 119, 122, 126]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [130, 131, 142, 143, 146, 162, 163, 166]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [170, 186, 190, 202, 203, 206, 210, 213]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [214, 226, 230, 233, 234, 245, 246, 250]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [253, 254, 256, 257, 265, 267, 268, 269]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [270, 273, 274, 276, 277, 278, 279, 280]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [281, 282, 283, 286, 287, 288, 289, 290]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [291, 292, 293, 294, 295, 296, 297, 298]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [299, 300, 301, 302, 303, 304, 305, 307]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [308, 311, 312, 313, 314, 316, 317, 320]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [324, 325, 336, 337, 340, 344, 347, 348]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [360, 364, 367, 368, 379, 380, 384, 387]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [388, 391, 404, 407, 408, 419, 424, 427]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [428, 431, 439, 444, 448, 450, 451, 461]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [462, 464, 468, 484, 488, 504, 508, 515]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [528, 532, 548, 552, 555, 572, 575, 576]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [588, 596, 599, 612, 616, 632, 636, 652]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [656, 672, 676, 696, 700, 712, 713, 716]
theorem t18 : g18.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18]
#print axioms ok
end SevenProof.SerialCore302
