import MaskPilot
namespace SevenProof.SerialCore208
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 570, 587, 590, 592, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000010000970000000000000000000000000000001000000000000000000000000000000000080004b80000000000000000000000000000008000000000000000000000000000000000400025c012ffc000000000000000000000000400025c000000000000000000000000000200412e0097fe000000000000000000000000200012e0000000000000000000000000001002097004bff05fffe0000000000000000001000097004bff000000000000000000000000104b8975ff82ffff000000000000000000080004b8025ff8000000000000000000000000825c4baffc17fff97ffff0000000000000400025c012ffc17fff8000000000000000000400025d7fefffffcbffff8000000000000000012e0097fe0bfffc000000000000000000200012ebff7ffffe5ffffdfffff00000000000097004bff05fffe5ffffc0000000000001000097004bffffffffffefffff800000000000000025ff82ffff2ffffe000000000000000004b8025fffffffffff7ffffdffffd000000000012ffc17fff97ffff7ffffc0000000000025c012ffc17fffffffffffeffffe8000000000000000bfffcbffffbffffe000000000000000097fe0bffffffffffff7ffff4ffff400000000005fffe5ffffdfffff7ffff400000000004bff05fffe5ffffffffffffa7fffa0000000000000002ffffefffffbffffa0000000000000002ffff2ffffffffffffd3fffd07fe9000000000017ffff7ffffdffffd3fffd000000000017fff97ffff7fffffffffffe83ff480000000000000003ffffeffffe9fffe8000000000000000bffffbffffffffffff41ffa401d2000000000001fffff7ffff4ffff41ffa400000000005ffffdfffff7ffffffffffd200e9000000000000000003ffffa7fffa0ffd20000000000000000fffffbffffffffffe90074800040000000000001ffffd3fffd07fe900748000000000007ffffdffffd3fffff7feba400020000000000000000001fffe83ff4803a400000000000000000ffffe9fffffbff5d200010000000000000000000ffff41ffa401d2000100000000000007ffff4ffff41ffae91d208000000000000000000000000ffd200e9000080000000000000000007fffa0ffd748e9040000000000000000000000007fe90074800040000000000000000003fffd07fe90074820040000000000000000000000000003a400020000000000000000000000003ff4803a410020000000000000000000000000001d200010000000000000000000000001ffa401d2000100000000000000000000000000000000008000000000000000000000000000000e900008000000000000000000000000000000000400000000000000000000000000000074800040000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4529 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4529 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [11, 31, 33, 34, 35, 36, 37, 38]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [39, 40, 41, 42, 43, 44, 45, 46]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [47, 48, 49, 50, 51, 52, 53, 54]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [55, 56, 57, 58, 59, 60, 61, 62]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [63, 64, 65, 66, 67, 68, 69, 70]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [71, 72, 73, 74, 75, 76, 77, 78]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [79, 80, 81, 82, 83, 84, 85, 86]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [87, 88, 89, 90, 91, 92, 93, 94]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [95, 97, 114, 115, 117, 168, 170, 171]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [188, 190, 191, 192, 193, 194, 205, 207]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [208, 210, 211, 212, 213, 214, 215, 216]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [217, 218, 219, 220, 221, 222, 223, 224]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [225, 226, 227, 228, 229, 230, 231, 232]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [233, 234, 235, 236, 237, 238, 239, 240]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [241, 242, 243, 244, 245, 246, 247, 248]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [249, 250, 251, 252, 254, 274, 296, 316]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [318, 319, 336, 338, 339, 340, 341, 342]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [343, 344, 345, 346, 347, 348, 349, 350]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [351, 352, 353, 354, 355, 356, 357, 358]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [359, 360, 361, 362, 363, 364, 365, 366]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [367, 368, 369, 370, 371, 372, 373, 374]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [375, 376, 377, 378, 379, 380, 382, 399]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [400, 402, 422, 473, 475, 476, 477, 478]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [479, 490, 492, 493, 495, 496, 497, 498]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [499, 500, 501, 502, 503, 504, 505, 506]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [507, 508, 509, 511, 512, 513, 514, 515]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [516, 517, 518, 519, 520, 521, 522, 523]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [524, 525, 526, 527, 528, 529, 530, 531]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [532, 533, 534, 535, 536, 537, 538, 539]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [540, 541, 542, 543, 544, 545, 546, 547]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [548, 549, 551, 552, 553, 554, 555, 556]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [557, 558, 559, 601, 603, 604, 621, 623]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [624, 625, 626, 627, 628, 629, 630, 631]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [632, 633, 634, 635, 636, 637, 638, 639]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [640, 641, 642, 643, 644, 645, 646, 647]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [648, 649, 650, 651, 652, 653, 654, 655]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [656, 657, 658, 659, 660, 661, 662, 663]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [664, 665, 666, 667, 668, 669, 670, 671]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [672, 673, 674, 675, 676, 677, 678, 679]
theorem t38 : g38.all p=true := by decide
def g39 : List Nat := [680, 681, 682, 683, 684, 685, 687, 707]
theorem t39 : g39.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38 ++ g39
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39]
#print axioms ok
end SevenProof.SerialCore208
