import MaskPilot
namespace SevenProof.SerialCore320
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 570, 587, 590, 592, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000400025c0000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000001000000000000001000097000000001000097004bff0000000001000000000000001000097000000000000000000000000000000100000000000000000000000000000000000000400025c00000000400025c012ffc00000025c412ffc17fff8000400025c00000000400025c012ffc000000000400000000000000400025c00000000000000000000000000000001000097004bff000000097004bff05fffe000104bff75fffe5ffffc0097004bff000000097104bff05fffe0001000097000000001000097004bff00000000000000000000000000000025c012ffc17fff8000012ffc17fff97ffff0025d7fffffffff7ffffc12ffc17fff8000412ffdd7fff97ffff0025c012ffc00000025c012ffc17fff800000000000000000000000000004bff05fffe5ffffc00005fffe5ffffdfffff04bffffffffffff7ffff45fffe5ffffc00975fffffffffdfffff04bff05fffe000004bff05fffe5ffffc00000000000000000000000000017fff97ffff7ffffc00017ffff7ffffdffffd17ffffffffffffd3ffff97ffff7ffffc12ffffffffffffdffffd17fff97ffff000017fff97ffff7ffffc0000000000000000000000000005ffffdfffff7ffff40001fffff7ffff4ffffe5fffffffffffff45ffffdfffff7ffff45fffffffffffff4ffffe5ffffdfffff00005ffffdfffff7ffff40000000000000000000000000007ffffdffffd3fffd00001ffffd3fffd17ffff7fffffffffffe907ffffdffffd3ffff97ffffffffffffd17ffff7ffffdffffd00007ffffdffffd3fffd00000000000000000000000000007ffff4ffff41ffa400000ffff41ffa41fffff7fffffffff5d2007ffff4ffff45ffffdffffffffffffa41fffff7ffff4ffff400007ffff4ffff41ffa400000000000000000000000000003fffd07fe9007480000007fe90074801ffffd3fffd77fe9040003fffd07fe907ffffdfffffffffd74801ffffd3fffd07fe9000003fffd07fe900748000000000000000000000000000001ffa401d20001000000001d200010000ffff41ffa411d20000001ffa401d2007ffff4ffff5dffa410000ffff41ffa401d20000001ffa401d200010000000000000000000000000000000074800040000000000000040000000007fe90074800040000000074800040003fffd07fe9047480000007fe9007480004000000007480004000000000000000000000000000000000000010000000000000000000000000000001d200010000000000000010000000001ffa401d20001000000001d20001000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000074800040000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4754 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4754 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [11, 31, 33, 34, 35, 37, 91, 93]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [94, 114, 115, 117, 137, 159, 160, 161]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [162, 163, 164, 165, 166, 167, 168, 169]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [170, 171, 172, 173, 174, 175, 177, 197]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [219, 239, 241, 242, 243, 244, 245, 246]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [247, 248, 249, 250, 251, 252, 253, 254]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [255, 256, 257, 258, 259, 260, 261, 262]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [263, 264, 265, 266, 267, 268, 269, 270]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [271, 272, 273, 274, 275, 276, 277, 278]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [279, 280, 281, 282, 283, 284, 286, 287]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [288, 289, 290, 291, 292, 293, 294, 295]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [296, 297, 298, 299, 300, 301, 302, 303]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [304, 305, 306, 307, 308, 309, 310, 311]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [312, 313, 314, 315, 316, 317, 318, 319]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [320, 321, 322, 323, 324, 325, 326, 327]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [328, 329, 330, 331, 332, 333, 334, 335]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [336, 337, 338, 339, 340, 341, 342, 343]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [344, 345, 346, 347, 348, 349, 350, 351]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [373, 393, 395, 396, 413, 415, 416, 417]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [418, 419, 420, 421, 422, 423, 424, 425]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [426, 427, 428, 429, 430, 431, 432, 453]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [455, 456, 473, 475, 476, 477, 479, 499]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [552, 553, 555, 556, 557, 558, 559, 601]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [603, 604, 624, 625, 627, 681, 683, 684]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [685, 687, 707]
theorem t24 : g24.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24]
#print axioms ok
end SevenProof.SerialCore320
