import MaskPilot
namespace SevenProof.SerialCore131
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 570, 581, 590, 593]
def d : Nat := 0x40000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000001000000000100001002012000000000000000000000000000000100000000000000000008000000000800008010090000000000000000000000000000000800040000000004000040080480004008048080580904900000000004000000000400004008248000000020000200402400020040240402c0482480000000002000000000200012004124201200010020120201602412420160241652416c2482500001002012000100209202096124924008010090100b012092100b0120b2920b6124128000080100900048010490904b092592904908058090590905b092594905b492db4921b412814808058092490825849259492db49249402c0482c8482d8492ca482da596da490da0940a40402c04924a412c2496ca496da496ca49642416c2496d2496d24b6d2cb6d64a6d24a0d60a41642496d2496524b6d24b6d24b6d24b2520b6164b6924b6965b696536b6d3692506b0520b2124b6925b2925b6925b6925b6925b6925b0b25b492db4b2db5b29b5b69b5b293592905b0925b492db492db492db592db492db592d8590da5b6da594dadb4dadb49adb49ac9482d8492da496da496da496dac96da496dac96d2c86d2db6d6ca6d6da6d6da4d6da4d6da496c2496d24b6d24b6d64b6d64b6d6cb6d64b696c3696d26b6d36b6d26b6d26b6d24b6d24b612436925b6925b6b25b6b25b6b65b6b25b4b61b4b6935b69b5b6935b6935b6925b6925b4921b492db592db592db5b2db5b29b5b6da5b09a5b49adb492db49adb492db492db492da490da0949ac96dac96dad96dad94d2db6d2d84d0da4d6da496da4d6da496da496da496d2486d04a4d64a6d6cb6d6ca6d6da696da496d2686d24b6d24b6d24b6d24b6d24a6d24b69242682506b0524b65b6b6534b6d34b6924b69343682526925b6925b6925b692534925b4921341283582925b2935b69a5b6925b4925b4921b412134929b492db4929b4921a412924901a0101281482d8492db4d2da0929a490da0909a0901a01492496da494d2490d208492480d0080940a416c2496da496d0494d2486d0484d0480d0084904a4d24869048490400900048040080000a412436824a682406804248240680404804008012492434820248200400024020040000520921b4125341203402124120340202402004000240212410024000200000000020000000000920901a0101201002000120100200002000000009208010000100000000010000000000490480d00809008010000900801000010000000001000080000000000000000000000000000004804008000080000000008000000000000000000400000000000000000000000000000024020040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4397 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4397 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [1, 2, 4, 5, 6, 7, 10, 13]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [15, 16, 18, 19, 21, 22, 24, 27]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [30, 33, 35, 36, 38, 39, 41, 42]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [44, 47, 50, 53, 55, 58, 59, 61]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [62, 64, 67, 70, 73, 75, 78, 79]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [81, 82, 84, 87, 90, 93, 95, 98]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [101, 102, 104, 107, 110, 113, 115, 118]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [119, 121, 122, 124, 127, 130, 132, 133]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [135, 138, 141, 142, 143, 144, 147, 150]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [152, 153, 155, 158, 161, 163, 164, 166]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [167, 170, 172, 175, 178, 181, 183, 184]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [187, 190, 192, 195, 198, 201, 203, 204]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [206, 207, 210, 212, 215, 218, 221, 223]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [224, 226, 227, 230, 232, 235, 238, 241]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [243, 244, 246, 247, 249, 250, 252, 255]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [258, 261, 263, 264, 266, 267, 269, 270]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [272, 275, 278, 280, 281, 283, 284, 286]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [287, 289, 290, 291, 292, 295, 298, 300]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [301, 303, 304, 306, 307, 309, 312, 315]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [318, 320, 323, 324, 326, 327, 329, 332]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [335, 338, 340, 343, 344, 346, 347, 349]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [352, 355, 358, 360, 363, 366, 367, 369]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [372, 375, 378, 380, 383, 386, 387, 389]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [391, 392, 395, 398, 400, 403, 406, 409]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [412, 415, 417, 418, 420, 423, 426, 427]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [428, 429, 431, 432, 435, 437, 438, 440]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [443, 446, 448, 449, 451, 452, 455, 457]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [460, 463, 466, 468, 469, 471, 472, 474]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [475, 477, 480, 483, 486, 488, 489, 491]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [492, 495, 497, 500, 503, 506, 508, 509]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [511, 512, 514, 515, 517, 520, 523, 526]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [528, 529, 531, 532, 534, 535, 537, 540]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [543, 546, 548, 549, 551, 552, 554, 555]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [557, 560, 563, 565, 566, 568, 569, 571]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [572, 574, 575, 576, 577, 580, 583, 585]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [586, 588, 589, 591, 596, 597, 599, 600]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [603, 605, 608, 609, 611, 612, 614, 617]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [620, 623, 625, 628, 629, 631, 632, 634]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [637, 640, 643, 645, 648, 651, 652, 654]
theorem t38 : g38.all p=true := by decide
def g39 : List Nat := [657, 660, 663, 665, 668, 671, 672, 674]
theorem t39 : g39.all p=true := by decide
def g40 : List Nat := [676, 677, 680, 682, 683, 685, 688, 691]
theorem t40 : g40.all p=true := by decide
def g41 : List Nat := [694, 697, 700, 702, 703, 705, 708, 711]
theorem t41 : g41.all p=true := by decide
def g42 : List Nat := [712, 713, 714, 716, 717]
theorem t42 : g42.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38 ++ g39 ++ g40 ++ g41 ++ g42
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39,t40,t41,t42]
#print axioms ok
end SevenProof.SerialCore131
