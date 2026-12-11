import MaskPilot
namespace SevenProof.SerialCore323
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [550, 570, 581, 587, 590, 592, 594]
def d : Nat := 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400004008254000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000010020950209512ebd50000000000000000000100001002095000000000000000000000000000000100000000000000000000000000000000000000000000000000000000004008254082544baf54baf75ffbf5000000000400004008254082544baf540000000000000000000400004008254000000000000000000000000000000000000000000000000000100209512ebd52ebdd7fffd7feffdffff500010020950209512ebd52ebdd7fefd4000000001000010020950209512ebd5000000000000000000000000000000000000000000000000082544baf75ffff5ffbfffffff7fffffffef4082544baf54baf75ffff5ffbff7fffd40004008254082544baf54baf75ffbf50000000000000000000000000000000000000000000000412ebdd7fefffffffdffffffffffffffff7ffd12ebdd7fffd7fefffffffdffffffffbd0209512ebd52ebdd7fffd7feffdffff5000000000000000000000000000000000000000000000975ffbff7ffffffffffffffffffffdffbfffff75ffbfffffff7fffffffffffffffdfff44baf75ffff5ffbfffffff7fffffffef4000000000000000000000000000000000000000000012ffdffffffffffffffff7ffffffeffd77ffffeffdfffffffffffffffffffff7fefffffdd7fefffffffdffffffffffffffff7fe9000000000000000000000000000000000000000000005effffffffdfffffffbff5ffff5deba45fff7fffffffffffffffdfffffffbff5dfffffbff7ffffffffffffffffffffdffbff5d20000000000000000000000000000000000000000000015ffff7feffd7fffd77ae957ae91520817bffffffff7ffffffeffd7fffd77ae917ffdffffffffffffffff7ffffffeffd77ae90400000000000000000000000000000000000000000000015fbff5deba55eba454820548200400057fffdffbff5ffff5deba55eba4548205effffffffdfffffffbff5ffff5deba45482000000000000000000000000000000000000000000000000157ae91520815208010000100000000057effd77ae957ae915208152080100015ffff7feffd7fffd77ae957ae915208010000000000000000000000000000000000000000000000000000548200400004000000000000000000055eba4548205482004000040000000015fbff5deba55eba454820548200400000000000000000000000000000000000000000000000000000000010000000000000000000000000000001520801000010000000000000000000157ae91520815208010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000054820040000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4782 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4782 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [43, 54, 77, 81, 83, 94, 125, 191]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [202, 204, 205, 207, 208, 209, 210, 211]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [212, 213, 214, 215, 216, 217, 218, 219]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [220, 221, 222, 223, 224, 225, 226, 227]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [228, 229, 230, 231, 232, 233, 234, 235]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [236, 237, 238, 239, 240, 241, 242, 243]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [244, 245, 246, 247, 248, 249, 250, 251]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [252, 253, 254, 255, 256, 257, 258, 259]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [260, 261, 262, 263, 264, 265, 266, 267]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [268, 269, 270, 271, 272, 273, 274, 275]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [276, 277, 278, 279, 280, 281, 282, 283]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [284, 286, 287, 288, 289, 290, 291, 292]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [293, 294, 295, 296, 297, 298, 299, 300]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [301, 302, 303, 304, 305, 306, 307, 308]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [309, 310, 311, 312, 313, 314, 315, 316]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [317, 318, 319, 320, 321, 322, 323, 324]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [325, 326, 327, 328, 329, 330, 331, 332]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [333, 334, 335, 336, 337, 338, 339, 340]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [341, 342, 343, 344, 345, 346, 347, 348]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [349, 350, 351, 352, 353, 354, 355, 356]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [357, 358, 359, 360, 361, 362, 363, 364]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [365, 366, 367, 368, 369, 370, 371, 372]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [373, 374, 375, 376, 377, 378, 379, 380]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [381, 382, 383, 385, 390, 425, 456, 467]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [469, 487, 489, 493, 498, 500, 504, 506]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [507, 509, 511, 513, 527, 624, 635, 637]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [641, 664, 675]
theorem t26 : g26.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26]
#print axioms ok
end SevenProof.SerialCore323
