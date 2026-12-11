import MaskPilot
namespace SevenProof.SerialCore147
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 581, 587, 590, 593]
def d : Nat := 0x100000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000004000000000400004008248000000000000000000000000000000400000000000000000020000000002000000041240000000000000000000000000000002000100000000010000100209200010020920209612492400000000010000000001000010020920000000080000001049000000104901002092492000000000080000000008000400104908248000400824808258492490825849259492db49249400004008248000400824808258492490000041240400824924840082492ca484924924a0000000412400100041242092824965a4924209612496524b6d2496524b6d24b6d25b6d24b2d202096124924209612496524b6d249250020924b292124924b292124965b692d2492596900002092492824a092596925b492db69259492db492db496db492db4b6db596db496db596da59492db49259492db492db496db492cb48492596da4b492596da5b492db6da4b492cb6d248004924965a496d24b6da4b6d25b6da4b6d2db6d25b6d2db6d65b6d6db6f6db6965b6b6d34b6d25b6d24b6d25b6d65b6d2db6d65b696d24b6db696d24b6db6b6d25b6db492d25b69a4928092492db692db4b6db696db4b6db496db5b6db596da5b6dbdb6dadb6dedb6d2db4d6db496db496db596db5b6dbdb6da5b6dadb6dadb496db6d2db496db6d6db4b6db692484b4d24965a42492db6da5b6d6db6d25b696db6d25b6b6db6b6db4b6db7b6db5b6d35b6d25b6d25b6d65b696db6f6db6b6db7b6db4b6d35b6db5b6d25b6da5b6d2db6da5b692db69249202924b2db496925b6db496dadb6da496d2db6da496d2db4d6db696db4d6db496da496db496da596dadb4d2db6dedb6d6db4d6db696db496db696da4b6db496da4b6da496d24b4d24924002496da6925a4b6db6925b4b6d34925a4b6d3492425a6925b6d25b6925b692534925b692534b6d35b6d25b6d35b6da5b6925b6d25b6925b69253492db6925b492d34920a482924920800012d349249692db4d2490929a492490929a4920801492496da494d2490d208492490d2080969a496db496da496da494d2496da494d2490d2084924b4d24829208490400100049040000000a492492424a692482004249248200404904000012492434820248200400024820040000524925b692534924348212492434820248200400024821241000400020000000002000000000092492080101241000000124100000002000000009208010000100000000010000000000492490d20809208010000920801000010000000001000080000000000000000000000000000004904000000080000000008000000000000000000400000000000000000000000000000024820040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4414 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4414 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [1, 2, 4, 5, 7, 10, 11, 13]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [16, 18, 19, 21, 22, 23, 24, 26]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [27, 29, 30, 32, 33, 35, 36, 38]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [41, 44, 47, 50, 53, 56, 58, 59]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [61, 64, 67, 70, 73, 75, 78, 81]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [84, 87, 90, 93, 95, 96, 98, 99]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [101, 104, 107, 110, 112, 113, 115, 118]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [121, 124, 127, 130, 133, 135, 136, 138]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [139, 141, 144, 147, 150, 152, 155, 158]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [161, 164, 167, 170, 172, 175, 178, 181]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [184, 187, 189, 190, 192, 195, 198, 201]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [204, 207, 212, 215, 218, 221, 224, 227]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [229, 232, 235, 238, 241, 243, 244, 247]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [249, 252, 255, 258, 261, 263, 264, 266]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [267, 269, 272, 275, 278, 281, 283, 284]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [286, 287, 289, 292, 295, 298, 301, 303]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [306, 307, 309, 312, 315, 318, 320, 321]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [323, 326, 329, 332, 335, 338, 343, 346]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [349, 352, 355, 358, 360, 363, 366, 369]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [372, 375, 380, 383, 386, 389, 392, 395]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [397, 398, 400, 403, 406, 409, 411, 412]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [415, 417, 420, 423, 426, 429, 432, 435]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [437, 440, 443, 446, 449, 451, 452, 454]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [455, 457, 460, 463, 466, 469, 472, 474]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [475, 477, 480, 483, 486, 489, 491, 492]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [494, 497, 500, 503, 506, 509, 512, 514]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [515, 517, 520, 523, 526, 528, 529, 531]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [532, 534, 537, 540, 543, 546, 548, 549]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [551, 552, 554, 555, 557, 558, 560, 561]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [563, 564, 566, 567, 568, 569, 571, 572]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [574, 576, 577, 579, 580, 582, 583, 585]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [586, 588, 591, 597, 600, 603, 605, 606]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [608, 609, 611, 614, 616, 617, 619, 620]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [622, 623, 625, 628, 631, 634, 637, 640]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [643, 645, 646, 648, 649, 651, 654, 657]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [660, 662, 665, 668, 671, 674, 677, 680]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [682, 683, 685, 686, 688, 689, 691, 694]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [697, 699, 700, 702, 705, 708, 711, 714]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [717]
theorem t38 : g38.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38]
#print axioms ok
end SevenProof.SerialCore147
