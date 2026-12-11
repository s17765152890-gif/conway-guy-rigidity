import MaskPilot
namespace SevenProof.SerialCore327
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [550, 570, 587, 590, 592, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000400025c0000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000100009700097004bff000000000000000000010000100009700000000000000000000000000000010000000000000000000000000000000000000000000000000000000000400025c0025c012ffc12ffc17fff80000000040000400025c0025c012ffc000000000000000000040000400025c0000000000000000000000000000000000000000000000000001000097004bff04bff05fffe5fffe5ffffc00100009700097004bff04bff05fffe0000000010000100009700097004bff0000000000000000000000000000000000000000000000000025c012ffc17fff97fff97ffff7ffff7ffffc025c012ffc12ffc17fff97fff97ffff000400025c0025c012ffc12ffc17fff80000000000000000000000000000000000000000000000004bff05fffe5ffffdffffdffffffffff7ffff44bff05fffe5fffe5ffffdffffdfffff0097004bff04bff05fffe5fffe5ffffc0000000000000000000000000000000000000000000000017fff97ffff7ffffffffffffffdffffd3fffd17fff97ffff7ffff7fffffffffdffffd12ffc17fff97fff97ffff7ffff7ffffc000000000000000000000000000000000000000000000005ffffdffffffffff7ffff7ffff4ffff45fffe5ffffdfffffffffffffff7ffff4ffff45fffe5ffffdffffdffffffffff7ffff4000000000000000000000000000000000000000000000007ffffdffffdffffd3fffd3fffd07fe917ffff7fffffffffdffffdffffd3fffd17fff97ffff7ffffffffffffffdffffd3fffd0000000000000000000000000000000000000000000000007ffff4ffff4ffff41ffa41ffa401d201fffff7ffff7ffff4ffff4ffff41ffa45ffffdffffffffff7ffff7ffff4ffff41ffa40000000000000000000000000000000000000000000000003fffd07fe907fe900748007480004001ffffd3fffd3fffd07fe907fe90074807ffffdffffdffffd3fffd3fffd07fe90074800000000000000000000000000000000000000000000000001ffa401d2001d2000100001000000000ffff41ffa41ffa401d2001d200010007ffff4ffff4ffff41ffa41ffa401d20001000000000000000000000000000000000000000000000000000074800040000400000000000000000007fe90074800748000400004000000003fffd07fe907fe90074800748000400000000000000000000000000000000000000000000000000000000010000000000000000000000000000001d200010000100000000000000000001ffa401d2001d200010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000074800040000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4794 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4794 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [31, 51, 53, 54, 71, 73, 74, 75]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [77, 94, 95, 97, 117, 137, 179, 199]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [201, 202, 203, 204, 205, 206, 207, 208]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [209, 210, 211, 212, 213, 214, 215, 216]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [217, 218, 219, 220, 221, 222, 223, 224]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [225, 226, 227, 228, 229, 230, 231, 232]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [233, 234, 235, 236, 237, 238, 239, 240]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [241, 242, 243, 244, 245, 246, 247, 248]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [249, 250, 251, 252, 253, 254, 255, 256]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [257, 258, 259, 260, 261, 262, 263, 264]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [265, 266, 267, 268, 269, 270, 271, 272]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [273, 274, 275, 276, 277, 278, 279, 280]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [281, 282, 283, 284, 286, 287, 288, 289]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [290, 291, 292, 293, 294, 295, 296, 297]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [298, 299, 300, 301, 302, 303, 304, 305]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [306, 307, 308, 309, 310, 311, 312, 313]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [314, 315, 316, 317, 318, 319, 320, 321]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [322, 323, 324, 325, 326, 327, 328, 329]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [330, 331, 332, 333, 334, 335, 336, 337]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [338, 339, 340, 341, 342, 343, 344, 345]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [346, 347, 348, 349, 350, 351, 352, 353]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [354, 355, 356, 357, 358, 359, 360, 361]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [362, 363, 364, 365, 366, 367, 368, 369]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [370, 371, 372, 373, 374, 375, 376, 377]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [378, 379, 380, 381, 382, 383, 384, 385]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [386, 387, 388, 389, 390, 391, 413, 453]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [455, 456, 473, 475, 476, 493, 495, 496]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [497, 498, 499, 512, 513, 515, 516, 517]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [519, 539, 601, 621, 623, 624, 641, 643]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [644, 645, 647, 664, 665, 667, 687]
theorem t29 : g29.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29]
#print axioms ok
end SevenProof.SerialCore327
