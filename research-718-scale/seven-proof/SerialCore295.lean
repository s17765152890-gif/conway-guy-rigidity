import MaskPilot
namespace SevenProof.SerialCore295
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 550, 570, 581, 587, 590, 593]
def d : Nat := 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000100001002092000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000040000000004000040082480004008248082584924900000000004000000000400004008248000000000000000000000000000000400000000000000000000000000000000100001002092000100209202096124924209612496524b6d24925000010020920001002092020961249240000000001000000000100001002092000000000000000000000040000400824808258492490825849259492db49259492db492db496db492cb4808258492490825849259492db4924940000400824800040082480825849249000000000000000010020920209612496524b6d2496524b6d24b6d25b6d24b6d25b6d65b6d25b6d65b696524b6d2496524b6d24b6d25b6d24b2d202096124924209612496524b6d2492400000000000400825849259492db492db496db492db496db496db496db596db596dbdb6db596dadb4d2db496db492db496db596db496db596da59492db49259492db492db496db492490000000002096124b6d24b6d25b6d25b6d25b6d25b6d25b6d65b6d65b6f6db6f6db7b6db6b6d35b6d25b6d25b6d65b6d65b6f6db6d65b6b6d34b6d25b6d24b6d25b6d25b6d25b6d2492000000010492db496db496db496db496db496db496db596dadb6dbdb6dedb6dedb4d6db4d6db496db596db596dbdb6dbdb6dedb6dadb4d6db496db496db496db496db496db496da4904000000024925b6d25b6d25b6d25b6925b6d25b6965b6b6d35b6db7b6d35b6d35b6d25b6d25b6d65b6b6db6f6db7b6db7b6d35b6d35b6d25b6d25b6d25b6d25b6d25b6925b69243482000000000492496db496da496da494d2496da494d2db4d6db496db4d6db496da496db496da596dadb4d6db6dedb4d6db4d6db496db496db496da496db496da496da494d2490d2080100000000000124925b69253492434821249243482025a6925b6d25b6925b692534925b692534b6d35b6d25b6d35b6d25b6925b6d25b6925b692534925b6925349243482024820040000000000000000492490d2080920801000092080100001492496da494d2490d208492490d2080969a496db496da496da494d2496da494d2490d208492490d2080920801000010000000000000000000000248200400004000000000400000000012492434820248200400024820040000524925b692534924348212492434820248200400024820040000400000000000000000000000000000000100000000000000000000000000000009208010000100000000010000000000492490d20809208010000920801000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000024820040000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4699 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4699 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [1, 2, 4, 7, 10, 13, 16, 18]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [21, 22, 24, 27, 30, 33, 36, 38]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [41, 42, 44, 47, 50, 53, 58, 61]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [64, 67, 70, 73, 78, 81, 84, 87]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [90, 95, 98, 101, 104, 107, 110, 113]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [115, 118, 121, 124, 126, 127, 130, 132]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [135, 138, 141, 144, 146, 147, 149, 150]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [152, 155, 158, 161, 164, 166, 167, 169]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [170, 172, 175, 178, 181, 184, 186, 187]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [189, 190, 192, 195, 198, 201, 204, 206]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [207, 209, 210, 212, 215, 218, 221, 224]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [226, 227, 229, 230, 232, 235, 238, 241]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [244, 246, 247, 249, 250, 252, 255, 258]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [261, 263, 264, 266, 267, 269, 270, 272]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [273, 274, 275, 276, 278, 279, 280, 281]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [282, 283, 284, 286, 287, 288, 289, 290]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [291, 292, 293, 294, 295, 296, 297, 298]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [299, 300, 301, 302, 303, 304, 305, 306]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [307, 308, 309, 311, 312, 314, 315, 317]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [318, 320, 321, 323, 324, 326, 329, 332]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [335, 338, 340, 341, 343, 344, 346, 349]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [352, 355, 358, 360, 361, 363, 364, 366]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [369, 372, 375, 378, 380, 381, 383, 384]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [386, 389, 392, 395, 397, 398, 400, 401]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [403, 404, 406, 409, 412, 415, 418, 420]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [421, 423, 424, 426, 429, 432, 435, 437]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [438, 440, 443, 444, 446, 449, 452, 455]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [457, 460, 463, 466, 468, 469, 472, 474]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [477, 480, 483, 486, 489, 492, 497, 500]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [503, 506, 508, 509, 512, 514, 517, 520]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [523, 526, 528, 529, 532, 534, 537, 540]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [543, 546, 548, 549, 551, 552, 554, 557]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [560, 563, 566, 568, 569, 571, 572, 574]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [577, 580, 583, 586, 588, 591, 597, 600]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [603, 605, 608, 611, 614, 617, 620, 623]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [628, 631, 634, 637, 640, 645, 648, 651]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [654, 657, 660, 665, 668, 671, 674, 676]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [677, 680, 682, 685, 688, 691, 694, 696]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [697, 700, 702, 705, 708, 711, 714, 716]
theorem t38 : g38.all p=true := by decide
def g39 : List Nat := [717]
theorem t39 : g39.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38 ++ g39
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39]
#print axioms ok
end SevenProof.SerialCore295
