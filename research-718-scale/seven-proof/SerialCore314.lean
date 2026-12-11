import MaskPilot
namespace SevenProof.SerialCore314
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 550, 587, 590, 592, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000040000000025c0000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000001000000000100000000097000000009700000004bff0000000001000000000100000000097000000000000000000000000000000100000000000000000000000000000000040000000025c000000025c00000012ffc0000012ffc0000017fff8000000025c000000025c00000012ffc000000000400000000040000000025c00000000000000000000010000000009700000004bff0000004bff0000005fffe000005ffff000005ffffc0000004bff0000004bff0000005fffe0000000097000000009700000004bff0000000000000000000025c00000012ffc0000017fff8000017fff8000017ffff000017ffffc00007ffffc0000017fff8000017fffc000017ffff00000012ffc0000012ffc0000017fff80000000000000000004bff0000005fffe000005ffffc00005ffffc00005fffff00001fffffe00007ffffe000005ffffc00005fffff00001fffff0000005fffe000005fffe000005ffffc0000000000000000017fff8000017ffff000017ffffc00007ffffc00007fffff80001ffffff00003fffff000017ffffc00007fffff80001fffff8000017ffff000017ffff000007ffffc000000000000000005ffffc00001fffff00001fffff400007ffffe00007fffffc0000ffffff00001fffff00001fffffe00007fffffc0000fffffc00005fffff00001fffff000007ffff4000000000000000007ffffc00001ffffd00001ffffd000003fffff00003fffffc00007ffffd00001fffff80001ffffff00003fffffc00007ffffc00007ffffd00001ffffd000003fffd0000000000000000007ffff400000ffff400000ffff4000001fffff00001fffff400007ffff400000fffffc0000ffffff00001fffff400007ffff400007ffff400000ffff4000001ffa40000000000000000003fffd0000007fe90000007fe90000001ffffd000007fffd000003fffd0000007ffffc00007ffffd00001ffffd000003fffd000003fffd0000007fe9000000074800000000000000000001ffa40000001d200000001d200000000ffff4000001ffa4000001ffa40000007ffff400001ffff400000ffff4000001ffa4000001ffa40000001d2000000001000000000000000000000074800000000400000000040000000007fe90000000748000000074800000003fffd0000007fe90000007fe9000000074800000007480000000040000000000000000000000000000000010000000000000000000000000000001d200000000100000000010000000001ffa40000001d200000001d20000000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000074800000000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4734 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4734 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [11, 12, 13, 14, 15, 16, 17, 18]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [19, 20, 21, 22, 23, 24, 25, 26]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [27, 28, 29, 54, 55, 56, 57, 58]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [59, 60, 61, 62, 63, 64, 65, 66]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [67, 68, 69, 70, 71, 97, 98, 99]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [100, 101, 102, 103, 104, 105, 106, 107]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [108, 109, 110, 111, 112, 113, 114, 137]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [138, 139, 140, 141, 142, 143, 144, 145]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [146, 147, 148, 149, 150, 151, 152, 153]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [154, 155, 157, 179, 180, 181, 182, 183]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [184, 185, 186, 187, 188, 189, 190, 191]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [192, 193, 194, 195, 196, 197, 219, 220]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [221, 222, 223, 224, 225, 226, 227, 228]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [229, 230, 231, 232, 233, 234, 235, 236]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [237, 238, 239, 259, 261, 262, 263, 264]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [265, 266, 267, 268, 269, 270, 271, 272]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [273, 274, 275, 276, 277, 278, 279, 280]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [281, 282, 283, 284, 286, 287, 288, 289]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [290, 291, 292, 293, 294, 295, 296, 297]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [298, 299, 300, 301, 302, 303, 304, 305]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [306, 307, 308, 309, 310, 311, 312, 313]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [314, 315, 316, 317, 318, 319, 320, 321]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [322, 323, 324, 325, 326, 327, 328, 329]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [330, 331, 353, 354, 355, 356, 357, 358]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [359, 360, 361, 362, 363, 364, 365, 366]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [367, 368, 369, 370, 371, 372, 373, 393]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [395, 396, 397, 398, 399, 400, 401, 402]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [403, 404, 405, 406, 407, 408, 409, 410]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [411, 412, 413, 435, 436, 437, 438, 439]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [440, 441, 442, 443, 444, 445, 446, 447]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [448, 449, 450, 451, 452, 453, 454, 455]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [456, 479, 480, 481, 482, 483, 484, 485]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [486, 487, 488, 489, 490, 491, 492, 493]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [494, 495, 496, 521, 522, 523, 524, 525]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [526, 527, 528, 529, 530, 531, 532, 533]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [534, 535, 536, 537, 538, 539, 561, 563]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [564, 565, 566, 567, 568, 569, 571, 572]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [573, 574, 575, 576, 577, 578, 579, 580]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [604, 605, 606, 607, 608, 609, 610, 611]
theorem t38 : g38.all p=true := by decide
def g39 : List Nat := [612, 613, 614, 615, 616, 617, 618, 619]
theorem t39 : g39.all p=true := by decide
def g40 : List Nat := [620, 621, 647, 648, 649, 650, 651, 652]
theorem t40 : g40.all p=true := by decide
def g41 : List Nat := [653, 654, 655, 656, 657, 658, 659, 660]
theorem t41 : g41.all p=true := by decide
def g42 : List Nat := [661, 662, 663, 664, 689, 690, 691, 692]
theorem t42 : g42.all p=true := by decide
def g43 : List Nat := [693, 694, 695, 696, 697, 698, 699, 700]
theorem t43 : g43.all p=true := by decide
def g44 : List Nat := [701, 702, 703, 704, 705, 706, 707]
theorem t44 : g44.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38 ++ g39 ++ g40 ++ g41 ++ g42 ++ g43 ++ g44
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39,t40,t41,t42,t43,t44]
#print axioms ok
end SevenProof.SerialCore314
