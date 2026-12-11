import MaskPilot
namespace SevenProof.SerialCore204
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 570, 581, 587, 590, 592, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000010020950000000000000000000000000000001000000000000000000000000000000000080104a8000000000000000000000000000000800000000000000000000000000000000040082544baf540000000000000000000000004008254000000000000000000000000000200412a25d7aa000000000000000000000000200412a000000000000000000000000000100209512ebdd7fefd4000000000000000000100209512ebd5000000000000000000000000104a8975eebff7ea000000000000000000080104a8975ea800000000000000000000000082544baf75ffbff7fffd4000000000000040082544baf75ffbf50000000000000000000400825d7baffdffbfffea0000000000000000412a25d7baffdfa8000000000000000000200412ebdd7feffdffffffffbd00000000000209512ebdd7feffdffff50000000000000100209512ebff7feffffffffde8000000000000020975eebff7feffffa8000000000000000104a8975ffbff7ffffffffffdffa400000000104baf75ffbff7fffffffef40000000000082544baf75ffbffffffffffeffd200000000000004baffdffbffffffff7a00000000000000825d7baffdfffffffffff7feffd7480000000025d7feffdfffffffffff7fe9000000000412ebdd7feffdffffffffbff7feba4000000000000097fefffffffffffbff4800000000000012ebff7feffffffffdffbff5deba410000000004bff7ffffffffffdffbff5d2000000000975ffbff7ffffffffffdffaef5d20800000000000002f7fffffffeffdffae9000000000000025ffbffffffffffeffd77ae915208000000000017bffffffff7feffd77ae9040000000012ffdfffffffffff7feffd748a9040000000000000000affffbff7febbd748200000000000000bdffffffffbff7feba45482004000000000000057fffdffbff5deba45482000000000005effffffffdffbff5deba410020000000000000000000afdffaef5d22a4100000000000000002bfffeffdffaef5d20801000000000000000000057effd77ae91520801000000000000015ffff7feffd77ae915208000000000000000000000000abd748a9040080000000000000000002bf7febbd748a90400000000000000000000000055eba4548200400000000000000000015fbff5deba454820040000000000000000000000000002a410020000000000000000000000002af5d22a410020000000000000000000000000001520801000000000000000000000000157ae9152080100000000000000000000000000000000008000000000000000000000000000000a904008000000000000000000000000000000000400000000000000000000000000000054820040000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4517 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4517 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [23, 34, 36, 37, 39, 40, 41, 42]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [43, 44, 45, 46, 47, 48, 49, 50]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [51, 52, 53, 54, 55, 56, 57, 58]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [59, 60, 61, 62, 63, 64, 65, 66]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [67, 68, 69, 70, 71, 72, 73, 74]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [75, 76, 77, 78, 79, 80, 81, 82]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [83, 84, 85, 86, 87, 88, 89, 90]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [91, 92, 94, 95, 97, 101, 103, 114]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [125, 160, 171, 182, 184, 188, 193, 195]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [199, 201, 202, 204, 205, 206, 207, 208]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [210, 211, 212, 213, 214, 215, 216, 217]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [218, 219, 220, 221, 222, 223, 224, 225]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [226, 227, 228, 229, 230, 231, 232, 233]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [234, 235, 236, 237, 238, 239, 240, 241]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [242, 243, 244, 245, 246, 248, 249, 251]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [262, 308, 319, 330, 332, 336, 338, 339]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [341, 342, 343, 344, 345, 346, 347, 348]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [349, 350, 351, 352, 353, 354, 355, 356]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [357, 358, 359, 360, 361, 362, 363, 364]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [365, 366, 367, 368, 369, 370, 371, 372]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [373, 374, 375, 376, 377, 379, 380, 382]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [386, 388, 399, 410, 456, 467, 469, 473]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [478, 480, 484, 486, 487, 489, 490, 491]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [492, 493, 495, 496, 497, 498, 499, 500]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [501, 502, 503, 504, 505, 506, 507, 508]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [509, 511, 512, 513, 514, 515, 516, 517]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [518, 519, 520, 521, 522, 523, 524, 525]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [526, 527, 528, 529, 530, 531, 532, 533]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [534, 535, 536, 537, 538, 539, 540, 541]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [542, 543, 544, 545, 546, 547, 548, 549]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [551, 553, 558, 604, 615, 617, 621, 623]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [624, 626, 627, 628, 629, 630, 631, 632]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [633, 634, 635, 636, 637, 638, 639, 640]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [641, 642, 643, 644, 645, 646, 647, 648]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [649, 650, 651, 652, 653, 654, 655, 656]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [657, 658, 659, 660, 661, 662, 663, 664]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [665, 666, 667, 668, 669, 670, 671, 672]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [673, 674, 675, 676, 677, 678, 679, 681]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [682, 684, 695]
theorem t38 : g38.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38]
#print axioms ok
end SevenProof.SerialCore204
