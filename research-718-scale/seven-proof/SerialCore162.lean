import MaskPilot
namespace SevenProof.SerialCore162
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 570, 581, 587, 590, 593]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000400000000000000400824800000000000000000000000000000040000000000000000002000000000000002004124000000000000000000000000000000200010000000000000010020920000000010020961249240000000001000000000000001002092000000000000080104900000000080104b092492000000000080000000000000080104908248000000004008258492490004008258492db49249000004008248000000004008258492490000000200412c24924800000412c2496da492480000200412400000000200412c24965a4924001002096124b6d249242096124b6d25b6d24925002096124924001002096124b6d249240000104b0925b69249210020965b692db69249280104b09249200000104b0925b692db6924908258492db496db492594b2db596db496db492ca58492db4924908258492db496db4924940082596da4b6da492ca58492db6da4b6da49652c2496da4924800082496da4b6da5b6da49652cb6d25b6d25b6d2cb696db6f6db6d25b696534b6d25b6d2496524b6d65b6d2db6d24b296124b6db692db6965b4b6d25b6db692db4b29a5b692db69249280124b2db696db696db4b2da5b6db496db4b6da5b6d2db6dfdb6da594d2db496db496db492da596dbdb6db4b6da596d2db496db6da5b6d2db696db4b6db6d248694d24b6da4b6da49652c2496db6da5b6d2db696db4b6db6d25b696d34b6da5b6db7b6d34b6925b6d25b6d25b696534b6db7f6db696db4b6da5b6d25b6db4b69a5b6d2db6d2db69a4900292492db692db4b29a5b692db6db496da5b4d2db692db6da490d29a496db696db4d6da494d2496db496da594d2db496db6dedb6d2da696db496db496da694d24b6db4b6da4b6d248200024924b6d248694d24b6da4b6db692434a6924b6da4b6d348200524925b6d25b69243482124925b692434a6925b6d25b6d35b69a534925b6d25b6924348212492db692db4921a41000000924921a4100292492db692db4d20801092492db4921a4100000492496da490d20801000492490d20801492496db496da490d208492496da490d208010004924b4d2486904008000000004904008000024924b6d248690400000249248690400800000012492434820040000000024820040000124925b6924348200400124924348200400000000248212410020000000000000020000000000924921a4100200000000124100200000000000009208010000000000000010000000000492490d20801000000000920801000000000000001000080000000000000000000000000000004904008000000000000008000000000000000000400000000000000000000000000000024820040000000000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4434 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4434 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [1, 2, 4, 7, 10, 13, 16, 18]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [19, 21, 22, 24, 25, 27, 30, 31]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [33, 35, 36, 38, 41, 42, 43, 44]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [46, 47, 49, 50, 52, 53, 55, 58]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [61, 64, 67, 70, 73, 76, 78, 79]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [81, 84, 87, 90, 93, 95, 96, 98]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [101, 104, 107, 110, 112, 113, 115, 118]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [121, 124, 127, 129, 130, 132, 135, 138]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [141, 144, 147, 150, 153, 155, 156, 158]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [159, 161, 164, 167, 170, 172, 173, 175]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [178, 181, 183, 184, 187, 189, 190, 192]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [195, 198, 201, 204, 206, 207, 209, 212]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [215, 218, 221, 224, 227, 232, 235, 238]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [241, 243, 244, 247, 249, 250, 252, 255]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [258, 260, 261, 263, 264, 266, 267, 269]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [272, 275, 278, 281, 283, 284, 286, 287]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [289, 292, 295, 298, 301, 303, 304, 306]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [307, 309, 312, 315, 318, 320, 321, 323]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [326, 327, 329, 331, 332, 335, 337, 338]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [340, 343, 346, 349, 352, 355, 363, 366]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [369, 372, 375, 378, 380, 381, 383, 386]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [389, 392, 395, 397, 398, 400, 403, 406]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [409, 412, 414, 415, 417, 420, 423, 426]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [429, 431, 432, 434, 435, 437, 440, 443]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [446, 449, 452, 455, 457, 458, 460, 463]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [466, 468, 469, 472, 474, 475, 477, 480]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [483, 486, 489, 491, 492, 494, 497, 500]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [503, 506, 509, 511, 512, 514, 517, 520]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [523, 526, 528, 529, 532, 534, 535, 537]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [538, 540, 541, 543, 544, 545, 546, 547]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [548, 549, 551, 552, 554, 556, 557, 559]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [560, 562, 563, 565, 566, 568, 569, 571]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [572, 574, 577, 580, 583, 586, 588, 589]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [591, 597, 600, 603, 605, 606, 608, 611]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [612, 614, 616, 617, 620, 622, 623, 625]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [628, 631, 634, 636, 637, 639, 640, 642]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [645, 648, 651, 654, 657, 660, 663, 665]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [666, 668, 669, 671, 674, 677, 680, 682]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [683, 685, 688, 691, 693, 694, 697, 699]
theorem t38 : g38.all p=true := by decide
def g39 : List Nat := [700, 702, 705, 708, 711, 714, 716, 717]
theorem t39 : g39.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38 ++ g39
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39]
#print axioms ok
end SevenProof.SerialCore162
