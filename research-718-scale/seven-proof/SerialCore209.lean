import MaskPilot
namespace SevenProof.SerialCore209
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 581, 587, 590, 592, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000400825c0000000000000000000000000000004000000000000000000000000000000000000412e0000000000000000000000000000002000000000000000000000000000000000000209712ebff000000000000000000000000100209700000000000000000000000000000010020975ff800000000000000000000000000104b800000000000000000000000000000080104baffdfffff8000000000000000000000825c4baffc000000000000000000000000400825c4bafffffc000000000000000000000000825d7fe000000000000000000000000000412e25d7ffffffffffc000000000000000000412ebff7ffffe000000000000000000000209712ebff7fffffffe000000000000000000000012ebfffff00000000000000000000000020975ffbfffffffffffffc00000000000000000975fffffffffff000000000000000000104baffdfffffffffffffe00000000000000000000025ffffffff800000000000000000000004bafffffffffffffffffff400000000000000012ffffffffffffff0000000000000000025d7ffffffffffffffffffa000000000000000000000bfffffffff800000000000000000000097ffffffffffffffffffffd00000000000000005ffffffffffffffd00000000000000004bffffffffffffffffffffe8000000000000000000002fffffffffe8000000000000000000002fffffffffffffffffffffa400000000000000017ffffffffffffff400000000000000017ffffffffffffffffffffd20000000000000000000003fffffffffa000000000000000000000bffffffffffffffffffd74800000000000000001fffffffffffffe900000000000000005ffffffffffffffffffeba400000000000000000000003ffffffff48000000000000000000000ffffffffffffff7feba410000000000000000001fffffffffff5d2000000000000000007fffffffffffffbff5d208000000000000000000000001fffffae900000000000000000000000ffffffffdffae91d208000000000000000000000fffffdffae9040000000000000000007ffffffffffd748e904000000000000000000000000000ffd74820000000000000000000000007ffffeba474820040000000000000000000000007feba474820000000000000000000003fffff7feba410020000000000000000000000000000003a410000000000000000000000000003ff5d208010000000000000000000000000000001d208010000000000000000000000001ffae91d2080000000000000000000000000000000000008000000000000000000000000000000e904000000000000000000000000000000000000400000000000000000000000000000074820040000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4540 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4540 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [20, 22, 23, 24, 25, 26, 27, 28]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [29, 30, 31, 32, 33, 34, 35, 36]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [37, 38, 39, 40, 41, 42, 43, 44]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [45, 46, 47, 48, 49, 50, 51, 52]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [53, 54, 55, 56, 57, 58, 59, 60]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [61, 62, 63, 64, 65, 66, 67, 68]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [69, 70, 71, 72, 73, 74, 75, 76]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [77, 78, 79, 80, 81, 82, 83, 84]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [85, 86, 87, 88, 89, 90, 91, 92]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [93, 94, 95, 96, 97, 98, 99, 100]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [101, 102, 103, 104, 105, 106, 108, 194]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [196, 197, 199, 200, 201, 202, 203, 204]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [205, 206, 207, 208, 209, 210, 211, 212]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [213, 214, 215, 216, 217, 218, 219, 220]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [221, 222, 223, 224, 225, 226, 227, 228]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [229, 230, 231, 232, 233, 234, 235, 236]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [237, 238, 239, 240, 241, 242, 243, 244]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [245, 246, 247, 248, 249, 250, 251, 252]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [253, 254, 255, 256, 257, 258, 259, 260]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [261, 262, 263, 265, 325, 327, 328, 329]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [330, 331, 332, 333, 334, 335, 336, 337]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [338, 339, 340, 341, 342, 343, 344, 345]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [346, 347, 348, 349, 350, 351, 352, 353]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [354, 355, 356, 357, 358, 359, 360, 361]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [362, 363, 364, 365, 366, 367, 368, 369]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [370, 371, 372, 373, 374, 375, 376, 377]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [378, 379, 380, 381, 382, 383, 384, 385]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [386, 387, 388, 389, 390, 391, 393, 479]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [481, 482, 484, 485, 486, 487, 488, 489]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [490, 491, 492, 493, 494, 495, 496, 497]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [498, 499, 500, 501, 502, 503, 504, 505]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [506, 507, 508, 509, 511, 512, 513, 514]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [515, 516, 517, 518, 519, 520, 521, 522]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [523, 524, 525, 526, 527, 528, 529, 530]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [531, 532, 533, 534, 535, 536, 537, 538]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [539, 540, 541, 542, 543, 544, 545, 546]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [547, 548, 549, 551, 552, 553, 554, 555]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [556, 557, 558, 559, 560, 561, 562, 563]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [564, 565, 566, 567, 568, 569, 610, 612]
theorem t38 : g38.all p=true := by decide
def g39 : List Nat := [613, 614, 615, 616, 617, 618, 619, 620]
theorem t39 : g39.all p=true := by decide
def g40 : List Nat := [621, 622, 623, 624, 625, 626, 627, 628]
theorem t40 : g40.all p=true := by decide
def g41 : List Nat := [629, 630, 631, 632, 633, 634, 635, 636]
theorem t41 : g41.all p=true := by decide
def g42 : List Nat := [637, 638, 639, 640, 641, 642, 643, 644]
theorem t42 : g42.all p=true := by decide
def g43 : List Nat := [645, 646, 647, 648, 649, 650, 651, 652]
theorem t43 : g43.all p=true := by decide
def g44 : List Nat := [653, 654, 655, 656, 657, 658, 659, 660]
theorem t44 : g44.all p=true := by decide
def g45 : List Nat := [661, 662, 663, 664, 665, 666, 667, 668]
theorem t45 : g45.all p=true := by decide
def g46 : List Nat := [669, 670, 671, 672, 673, 674, 675, 676]
theorem t46 : g46.all p=true := by decide
def g47 : List Nat := [677, 678, 679, 680, 681, 682, 683, 684]
theorem t47 : g47.all p=true := by decide
def g48 : List Nat := [685, 686, 687, 688, 689, 690, 691, 692]
theorem t48 : g48.all p=true := by decide
def g49 : List Nat := [693, 694, 695, 696, 698]
theorem t49 : g49.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38 ++ g39 ++ g40 ++ g41 ++ g42 ++ g43 ++ g44 ++ g45 ++ g46 ++ g47 ++ g48 ++ g49
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39,t40,t41,t42,t43,t44,t45,t46,t47,t48,t49]
#print axioms ok
end SevenProof.SerialCore209
