import MaskPilot
namespace SevenProof.SerialCore231
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 550, 581, 587, 590, 593]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000400000000040000000824800000000000000000000000000000040000000000000000000000000000000000004000000000000000000200000000020000000412400000001000000020920000002092020041249240000000001000000000100000002092000000000000000100000000010000100209200000000800000010490000001049010020924920000082480801049249080104925949092492494000000082480000008248080104924900000400004008248000400824808258492490000041240400824924840082492ca484924924a0041249652424924965242492cb6d25a4924b2d2020041249242004124965242492492500209202096124924209612496524b6d249250020924b292124924b292124965b692d249259690924b2db496924b2db4b6925b6db49692596da594909249259490924b2db59692492cb5849259492db49259492db492db496db492cb48492596da4b492596da4b492db6da5b492cb6d2da496db6d2da496db7d6da4b6db6965a4b6d3cb6d25a492cb6d65a496db6f6da4965b6b6d24b6d25b6d24b6d25b6d65b6d2db6d65b692d24b6db692d24b6db6b6d25b6db4b6d25b6df5b692db6de5b692db6fedb696db4f2db4969a5b6db596925b6dbdb692db6dedb692db4d6db496db496db596db4b6dbdb6da4b6dadb6da4b496db6d2db496db7d6db4b6db796da4b6dbfb6da4b6d3db6da5b6d7db6d25b696db6d25a4b6db6b6da4b6db7b6da5b6d35b6d25b6d25b6d65b692db6f6db692db7b6db492d35b6db4b2d25b69e5b6d2db6fedb692db4f6db692db5f6db496da5b6db496dadb6da49692db6da49692db4d6db696db4d6db496da496db496da496dadb4d24b6dedb6d24b4d6da6924b496da796da4b4d2db6da4b6d7db6d24b696db6d24b696da6925b4b6db6925a4b6d34925a4b6d3492425a6925b6d25b6925b692534925b69253492435a692492d35b69a492125349249212534b6d3492d25b6db492da5b69a492d25b69a49212d349249692db4d2490929a492490929a4920801492496da494d2490d208492490d208092080149249248494d2490400849249040080969a4924b496da69248494d249248494d2490400a492492424a69248200424924820040490400001249243482024820040002482004000040000124924100202482000000248200000005249249212534924100212492410020248200000924920801012410000001241000000020000000092080100001000000000100000000000000009208000000100000000010000000000492490400809208000000920800000010000000049040000000800000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000024820000000400000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4562 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4562 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [4, 7, 10, 13, 16, 18, 19, 21]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [22, 24, 27, 30, 33, 35, 36, 41]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [44, 47, 50, 53, 56, 58, 59, 61]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [64, 67, 70, 73, 75, 81, 84, 87]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [90, 93, 95, 96, 98, 99, 101, 104]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [107, 110, 112, 113, 115, 118, 121, 124]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [127, 130, 133, 135, 136, 138, 139, 141]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [144, 146, 147, 149, 150, 152, 155, 158]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [161, 164, 167, 170, 172, 175, 178, 181]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [184, 186, 187, 189, 190, 192, 195, 198]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [201, 204, 207, 212, 215, 218, 221, 224]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [226, 227, 229, 232, 235, 238, 241, 243]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [244, 247, 249, 252, 255, 258, 261, 263]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [264, 266, 267, 269, 272, 275, 278, 281]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [283, 284, 286, 287, 289, 292, 295, 298]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [301, 303, 306, 307, 309, 312, 315, 318]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [320, 321, 323, 324, 326, 329, 332, 335]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [338, 343, 346, 349, 352, 355, 358, 360]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [361, 363, 364, 366, 369, 372, 375, 380]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [383, 386, 389, 392, 395, 397, 398, 400]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [401, 403, 404, 406, 409, 411, 412, 415]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [417, 420, 423, 426, 429, 432, 435, 437]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [438, 440, 443, 444, 446, 449, 451, 452]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [454, 455, 457, 460, 463, 466, 468, 469]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [474, 475, 477, 480, 483, 486, 489, 491]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [492, 494, 497, 500, 503, 506, 514, 517]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [520, 523, 526, 528, 529, 531, 532, 534]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [537, 540, 543, 545, 546, 551, 554, 557]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [560, 563, 566, 568, 569, 571, 572, 574]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [577, 580, 583, 585, 591, 597, 600, 603]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [605, 606, 608, 609, 611, 614, 617, 620]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [622, 623, 625, 628, 631, 634, 637, 640]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [643, 645, 646, 648, 649, 651, 654, 657]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [660, 662, 665, 668, 671, 674, 677, 680]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [682, 683, 685, 686, 688, 689, 691, 694]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [696, 697, 699, 700, 702, 705, 708, 711]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [714, 717]
theorem t36 : g36.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36]
#print axioms ok
end SevenProof.SerialCore231
