import MaskPilot
namespace SevenProof.SerialCore292
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 570, 587, 590, 592, 593, 594]
def d : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000100009700000000000000000000000000000010000000000000000000000000000000000001000000000000000000000000000000000080004b8000000000000000000000000000400825c012ffc000000000000000000000000400025c000000000000000000000000000000400025c000000000000000000000000000200412e0097fe000000000000000000000000209712ebff05fffe0000000000000000001002097004bff0000000000000000000000001000097004bff000000000000000000000000104b8975ff82ffff000000000000000000080104baffdfffff97ffff0000000000000000825c4baffc17fff8000000000000000000400025c012ffc17fff8000000000000000000400025d7fefffffcbffff8000000000000000412e25d7ffffffffffdfffff0000000000200012ebff7ffffe5ffffc0000000000000000097004bff05fffe5ffffc0000000000000000097004bffffffffffefffff800000000010000975ffbfffffffffffffdffffd0000000004b8025fffffffffff7ffffc00000000000000012ffc17fff97ffff7ffffc00000000000000012ffc17fffffffffffeffffe80000000025c012fffffffffffffffffff4ffff40000000097fe0bffffffffffff7ffff40000000000000005fffe5ffffdfffff7ffff40000000000000005fffe5ffffffffffffa7fffa000000004bff05fffffffffffffffffffd07fe9000000002ffff2ffffffffffffd3fffd00000000000000017ffff7ffffdffffd3fffd00000000000000017ffff7fffffffffffe83ff48000000017fff97ffffffffffffffffffa401d2000000000bffffbffffffffffff41ffa40000000000000001fffff7ffff4ffff41ffa40000000000000001fffff7ffffffffffd200e90000000005ffffdfffffffffffffeffd74800040000000000fffffbffffffffffe90074800000000000000001ffffd3fffd07fe90074800000000000000001ffffd3fffff7feba4000200000000007ffffdfffffffffff5d23a410000000000000000ffffe9fffffbff5d200010000000000000000000ffff41ffa401d200010000000000000000000ffff41ffae91d2080000000000000007ffff4fffffdffae9040080000000000000000007fffa0ffd748e9040000000000000000000000007fe90074800040000000000000000000000007fe90074820040000000000000000003fffd07feba474820000000000000000000000003ff4803a410020000000000000000000000000001d200010000000000000000000000000000001d200010000000000000000000000001ffa401d208010000000000000000000000000000e9000080000000000000000000000000000000004000000000000000000000000000000000000400000000000000000000000000000074800040000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4677 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4677 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [40, 42, 43, 44, 45, 46, 57, 59]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [60, 62, 63, 64, 65, 66, 67, 68]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [69, 70, 71, 72, 73, 74, 75, 76]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [77, 78, 79, 80, 81, 82, 83, 84]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [85, 86, 87, 88, 89, 90, 91, 92]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [93, 94, 95, 97, 114, 115, 117, 168]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [170, 171, 188, 190, 191, 192, 193, 194]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [195, 196, 197, 198, 199, 200, 201, 202]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [203, 204, 205, 206, 207, 208, 209, 210]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [211, 212, 213, 214, 215, 216, 217, 218]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [219, 220, 221, 222, 223, 224, 225, 226]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [227, 228, 229, 230, 231, 232, 233, 234]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [235, 236, 237, 238, 239, 240, 241, 242]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [243, 244, 245, 246, 247, 248, 249, 250]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [251, 252, 254, 274, 296, 316, 318, 319]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [336, 338, 339, 340, 341, 342, 343, 344]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [345, 346, 347, 348, 349, 350, 351, 352]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [353, 354, 355, 356, 357, 358, 359, 360]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [361, 362, 363, 364, 365, 366, 367, 368]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [369, 370, 371, 372, 373, 374, 375, 376]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [377, 378, 379, 380, 381, 382, 383, 384]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [385, 386, 387, 388, 389, 390, 391, 392]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [393, 394, 395, 396, 397, 398, 399, 400]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [402, 422, 473, 475, 476, 477, 478, 479]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [490, 492, 493, 495, 496, 497, 498, 499]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [500, 501, 502, 503, 504, 505, 506, 507]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [508, 509, 511, 512, 513, 514, 515, 516]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [517, 518, 519, 520, 521, 522, 523, 524]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [525, 526, 527, 528, 530, 547, 548, 627]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [629, 630, 632, 633, 634, 635, 636, 637]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [638, 639, 640, 644, 646, 647, 649, 650]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [651, 652, 653, 654, 655, 656, 657, 658]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [659, 660, 661, 662, 663, 664, 665, 666]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [667, 668, 669, 670, 671, 672, 673, 674]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [675, 676, 677, 678, 679, 680, 681, 682]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [683, 684, 685, 687, 707]
theorem t35 : g35.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35]
#print axioms ok
end SevenProof.SerialCore292
