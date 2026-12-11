import MaskPilot
namespace SevenProof.SerialCore128
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 570, 581, 587, 593]
def d : Nat := 0x100000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000004000000000400004008208000000000000000000000000000000400000000000000000020000000002000020041040000000000000000000000000000002000100000000010000100209200010020920208610410400000000010000000001000010020820000000080000801049000080104901043082082000000000080000000008000480104108248000400824808258492490825849259410c308208400004008248000400824808218412410020041240412c249248410c2492ca08618410420000200412400120041242492c20961a4924209612496524b6d2496524b6d24b2d2186104309202096124924209612496504b0d249210430924b2925b6924b2921a69659690c308218490104b092492924b0925b69259692db49259492db492db496db492db4b6db596da490c25849259492db49259492db492cb496da492ca4869a596da4b6da596da5b4d2cb6d248610c2492ca496da496da496da4b6da4b6d25b6d24b6d2db6d25b6d2db6d6db6965b6b6d3496524b6d24b6d25b6d24b6d25b6d65b692db6965b696d34b6db696db4b6db4b2da5b69a4b2821a6925b692db692db692db4b6db496db4b6db4b6da5b6db5b6da5b6dadb6d2db4d6db492db496db496db496db596da5b6dadb6da5b6d2db6d2db696db6d2db696db696da4b6da49658434d24b6da4b6d2db6d2db696db6d2db696db696db4b6db6b6db4b6d35b6d25b6d25b6d25b6925b6d65b696db6b6db4b6db5b6db4b6da5b6da5b6d25b6da5b692db692db692db492cb0829a4b2db4b69a5b6da5b6d2db6da596d2db4d2db692db4d6db496da496db496da496da494d2596dadb4d2db6d6db696db496db696da496db496da4b6da4b6d24b6d24b6d24a69248610c2496da6965b4b6d34b6da4b6d34b2c24a6924b6d25a6925b692534925b6925349243486124b6d35b6da5b6925b6d25b6925b692534925b692d3492db4921a492924921a410124308218612d34d2cb0929a492db4929a49218410924961a414d2490d208492490d20809218410c30969a496da494d2496da494d2490d2084924b0d208692484904009000490400800008410430c20a6924861042492486904049040080104904308202482004000248200400004208218610534924348212492434820248200400024821041002400020000000002000000000082082184101241002000124100200002000000008208010000100000000010000000000410410c20809208010000920801000010000000001000080000000000000000000000000000004104008000080000000008000000000000000000400000000000000000000000000000020820040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4394 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4394 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [1, 2, 3, 4, 7, 9, 10, 13]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [15, 16, 18, 19, 21, 22, 24, 27]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [30, 33, 36, 38, 39, 41, 42, 44]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [47, 50, 53, 55, 56, 58, 61, 64]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [67, 70, 73, 75, 76, 78, 81, 84]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [87, 90, 92, 93, 95, 98, 101, 104]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [107, 110, 113, 115, 116, 118, 121, 124]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [127, 130, 132, 133, 135, 138, 141, 144]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [147, 150, 152, 153, 155, 158, 161, 164]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [167, 169, 170, 172, 175, 178, 181, 184]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [187, 190, 192, 195, 198, 201, 204, 207]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [209, 210, 212, 215, 218, 221, 223, 224]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [227, 229, 232, 235, 238, 241, 243, 244]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [246, 247, 249, 252, 255, 258, 261, 263]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [264, 266, 267, 269, 272, 275, 278, 281]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [283, 284, 286, 287, 289, 292, 295, 298]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [300, 301, 303, 304, 306, 307, 309, 312]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [315, 318, 321, 323, 326, 327, 329, 332]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [335, 338, 340, 341, 343, 346, 349, 352]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [355, 358, 360, 363, 366, 369, 372, 375]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [377, 378, 380, 383, 386, 389, 392, 395]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [397, 400, 403, 406, 409, 412, 415, 417]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [418, 420, 423, 426, 429, 432, 434, 435]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [437, 440, 443, 446, 449, 452, 454, 455]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [457, 460, 463, 466, 469, 471, 472, 474]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [475, 477, 480, 483, 486, 489, 492, 494]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [495, 497, 500, 503, 506, 508, 509, 511]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [512, 514, 517, 520, 523, 526, 528, 529]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [531, 532, 534, 537, 540, 543, 546, 548]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [549, 551, 552, 554, 557, 560, 563, 565]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [566, 568, 569, 571, 572, 574, 577, 578]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [580, 583, 584, 585, 586, 588, 589, 591]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [596, 597, 600, 602, 603, 605, 606, 608]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [611, 612, 614, 617, 620, 623, 625, 626]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [628, 631, 634, 636, 637, 640, 642, 643]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [645, 648, 651, 654, 657, 660, 662, 663]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [665, 668, 671, 674, 677, 679, 680, 682]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [685, 688, 691, 694, 697, 700, 702, 703]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [705, 708, 709, 711, 714, 717]
theorem t38 : g38.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38]
#print axioms ok
end SevenProof.SerialCore128
