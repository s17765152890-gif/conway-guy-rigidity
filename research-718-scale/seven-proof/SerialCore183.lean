import MaskPilot
namespace SevenProof.SerialCore183
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 550, 570, 581, 587, 590, 593]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000040000400824800000000000000000000000000000040000000000000000000000000000200002004124000000000000000000000000000000200000000000000000000000100001002092020961249240000000000000000000100001002092000000000000000000800008010490104b092492000000000000000000008000080104900000000000000000040082480825849259492db492490000000000400004008248082584924900000000000020041240412c2492ca496da492480000000002000020041240412c24924800000000000100209612496524b6d24b6d25b6d24924000010020920209612496524b6d24924000000080104b0924b2925b6965b692db692492000008010490104b0924b2925b69249200000004008258492db492db4b6db496db496db49248400825849259492db492db496db4924900000412c2496da596da5b6dadb6da4b6da4924200412c2492ca496da496da4b6da4924800002096124b6d2db6d2db6d6db6d25b6d25b69243096124b6d24b6d25b6d25b6d25b6d249210020965b696db6b6db6b6db7b6db692db492184b0925b6925b692db692db692db69249080104b2db4b6db5b6db5b6dbdb6db496da490d258492db496db496db496db496db496da490c258492db6dadb6dedb6dedb6d6db6d248690c2496da4b6da4b6da4b6da4b6da4b6d248612c2496db6d6db6f6db6f6db6b6db69243486124b6d25b6d25b6d25b6d25b6d25b69243496124b6d25b6db7b6db5b6db5b6da5b69a4100212492db692db692db692db492db4921a430925b692db6dbdb6dadb6dadb6d2db4d20801092496db496db496db496da496da490d218492db496db496db6d6db696db696da490d208000024924b6da4b6d24b6d24a6924869040084924b6da4b6db6b6db4b6d34b6d24869040000124925b6d25b6925b692534924348200424925b6d25b6d25b6da5b6925b69243482004000000092492db4929a4921a41012410020000092492db692db4d2db4929a4921a410020000000492496da494d2490d208092080100000492496db496da496da494d2490d208010000000000002492486904049040080000800000000024924b6d24a692486904049040080000000000012492434820248200400004000000000124925b6925349243482024820040000000000000000012410020000200000000000000000000924921a4101241002000020000000000000000009208010000100000000000000000000492490d20809208010000100000000000000000000000080000000000000000000000000000004904008000080000000000000000000000000000400000000000000000000000000000024820040000400000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4474 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4474 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [1, 2, 4, 7, 10, 13, 16, 18]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [19, 21, 22, 24, 27, 30, 33, 36]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [38, 39, 41, 42, 44, 47, 50, 53]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [55, 56, 58, 59, 61, 62, 64, 65]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [66, 67, 70, 71, 72, 73, 75, 76]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [78, 81, 82, 83, 84, 86, 87, 89]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [90, 92, 93, 95, 98, 101, 104, 107]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [110, 113, 115, 118, 121, 124, 127, 130]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [135, 138, 141, 144, 147, 150, 155, 158]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [161, 164, 167, 170, 172, 175, 178, 181]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [184, 187, 190, 192, 193, 195, 196, 198]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [199, 201, 202, 203, 204, 207, 209, 210]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [212, 213, 214, 215, 218, 219, 220, 221]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [223, 224, 226, 227, 229, 230, 232, 235]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [238, 241, 243, 244, 246, 247, 249, 252]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [255, 258, 261, 263, 264, 266, 267, 269]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [272, 275, 278, 281, 283, 284, 286, 287]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [289, 292, 295, 298, 301, 303, 304, 306]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [307, 309, 312, 315, 318, 321, 323, 324]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [326, 327, 329, 332, 335, 338, 340, 341]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [343, 344, 346, 347, 349, 350, 351, 352]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [355, 357, 358, 360, 361, 363, 366, 367]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [368, 369, 371, 372, 374, 375, 377, 378]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [380, 383, 386, 389, 391, 392, 394, 395]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [397, 400, 403, 406, 409, 412, 415, 420]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [423, 426, 429, 432, 435, 437, 440, 443]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [446, 449, 452, 455, 457, 460, 463, 466]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [469, 472, 474, 475, 477, 480, 483, 486]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [488, 489, 492, 494, 495, 497, 498, 499]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [500, 501, 503, 504, 505, 506, 507, 508]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [509, 511, 512, 514, 515, 516, 517, 519]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [520, 522, 523, 525, 526, 528, 529, 531]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [532, 534, 537, 540, 543, 546, 548, 549]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [551, 552, 554, 557, 560, 563, 566, 568]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [569, 571, 572, 574, 577, 580, 583, 586]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [588, 589, 591, 597, 600, 603, 605, 606]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [608, 609, 611, 612, 614, 617, 620, 623]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [625, 626, 628, 629, 631, 632, 634, 635]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [636, 637, 640, 642, 643, 645, 646, 647]
theorem t38 : g38.all p=true := by decide
def g39 : List Nat := [648, 651, 652, 653, 654, 656, 657, 659]
theorem t39 : g39.all p=true := by decide
def g40 : List Nat := [660, 662, 663, 665, 668, 671, 674, 676]
theorem t40 : g40.all p=true := by decide
def g41 : List Nat := [677, 679, 680, 682, 685, 688, 691, 694]
theorem t41 : g41.all p=true := by decide
def g42 : List Nat := [697, 700, 705, 708, 711, 714, 717]
theorem t42 : g42.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38 ++ g39 ++ g40 ++ g41 ++ g42
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39,t40,t41,t42]
#print axioms ok
end SevenProof.SerialCore183
