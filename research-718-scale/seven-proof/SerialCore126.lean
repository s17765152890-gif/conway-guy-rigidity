import MaskPilot
namespace SevenProof.SerialCore126
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 570, 581, 587, 590]
def d : Nat := 0x40000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000001000000000100001002090000000000000000000000000000000100000000000000000008000000000800008010480000000000000000000000000000000800040000000004000040082400004008240082504924000000000004000000000400004008240000000020000200412000020041200412824920000000000020000000002000120041202090000100209002094124900209412494124b492480100001002090000100209002094124900008010480104a092480104a0924a0925a4924008000080104800048010480924a09258492400825049250492d249250492d2492d249692410824008250492400825049250492d2492004128249282496924928249692596924b492084120041282492024928249692496924b492494124b4924b4925b4924b492db4965a4905209412494124b492494124b4924b4925a4924a0925a4965a492da4965a496d24b6d2482904a0924a0925a4925a4925a492da492d2496d2492d24b6d2496d24b6d25b6925b692d349250492d2492d2496d2492d2496d2596924b692596925b492db6925b492db492da4969a4928249692496924b6924b6924b492db4925b492db492da496db496da496da4b6d24b4d25b4924b4925b4925b4925b4965a496da4b6da496d24b6d24b6925b6d24b6925b6925a492da4925a492d2492da492d24b6d24b6925b6d24b6925b6925b492db692db492d3496d2496d2496d249692496d2596925b692db492db496db492da496da496d2496da496924b6924b6924b4924b4920a492cb492da496da496d24b6da496d24b4d24b6924b4d25b4925a4925b4925a4925a490524965a4b6d24b6d25b6925b4925b6925a4925b4925a492da492d2492d2492d248292482904a0925b6925b492d3492da492d3492d248292492d249692496924149249692414924148250492d3496da49692496d2496924969241492496924b4924b4920a492024920a4100241082496924b4d24b4920a4924b4920a4920a410024925a4905249052080124905208012084124b4925a4925a490524925a490524905208012490d248292480904009000090400800008012492d24829248290400924829040090400800049241482004820040000482004000040092496924149241482004924148200482004000048202410024000200000000020000000000024920a4100241002000024100200002000000001208010000100000000010000000000012490520801208010000120801000010000000001000080000000000000000000000000000000904008000080000000008000000000000000000400000000000000000000000000000004820040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4391 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4391 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [1, 2, 4, 5, 7, 10, 12, 13]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [15, 16, 18, 19, 21, 22, 24, 25]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [27, 30, 33, 35, 36, 38, 39, 41]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [42, 44, 45, 47, 50, 52, 53, 55]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [56, 58, 59, 61, 64, 67, 70, 72]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [73, 75, 76, 78, 79, 81, 84, 87]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [89, 90, 92, 93, 95, 96, 98, 101]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [104, 107, 110, 112, 113, 115, 116, 118]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [119, 121, 124, 127, 129, 130, 132, 133]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [135, 136, 138, 141, 144, 147, 149, 150]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [152, 153, 155, 156, 158, 161, 164, 166]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [167, 169, 170, 172, 173, 175, 178, 181]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [184, 187, 189, 190, 192, 193, 195, 198]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [201, 204, 206, 207, 209, 210, 212, 213]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [215, 218, 220, 221, 224, 226, 227, 229]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [230, 232, 235, 238, 240, 241, 243, 244]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [246, 247, 249, 250, 252, 255, 258, 260]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [261, 263, 264, 266, 267, 269, 270, 272]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [275, 278, 280, 281, 283, 284, 286, 287]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [289, 290, 292, 295, 297, 298, 300, 301]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [303, 304, 306, 307, 309, 310, 312, 315]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [318, 320, 321, 323, 324, 326, 329, 330]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [332, 335, 337, 338, 340, 341, 343, 344]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [346, 349, 352, 355, 357, 358, 360, 361]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [363, 366, 369, 372, 374, 375, 377, 378]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [380, 381, 383, 386, 389, 392, 394, 395]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [397, 398, 400, 403, 406, 409, 412, 414]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [415, 417, 418, 420, 421, 423, 426, 429]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [431, 432, 434, 435, 437, 438, 440, 443]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [446, 449, 451, 452, 454, 455, 457, 458]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [460, 463, 466, 468, 469, 471, 472, 474]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [475, 477, 478, 480, 483, 486, 489, 491]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [492, 494, 495, 497, 498, 500, 503, 505]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [506, 508, 509, 511, 512, 514, 515, 517]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [520, 523, 525, 526, 528, 529, 531, 532]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [534, 535, 537, 540, 543, 545, 546, 548]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [549, 551, 552, 554, 555, 557, 560, 562]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [563, 565, 566, 568, 569, 571, 572, 574]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [575, 577, 580, 582, 583, 585, 586, 588]
theorem t38 : g38.all p=true := by decide
def g39 : List Nat := [589, 591, 595, 597, 599, 600, 602, 603]
theorem t39 : g39.all p=true := by decide
def g40 : List Nat := [605, 606, 608, 609, 611, 614, 615, 617]
theorem t40 : g40.all p=true := by decide
def g41 : List Nat := [620, 622, 623, 625, 626, 628, 629, 631]
theorem t41 : g41.all p=true := by decide
def g42 : List Nat := [634, 637, 639, 640, 642, 643, 645, 646]
theorem t42 : g42.all p=true := by decide
def g43 : List Nat := [648, 651, 654, 657, 659, 660, 662, 663]
theorem t43 : g43.all p=true := by decide
def g44 : List Nat := [665, 666, 668, 671, 674, 676, 677, 679]
theorem t44 : g44.all p=true := by decide
def g45 : List Nat := [680, 682, 683, 685, 688, 691, 694, 697]
theorem t45 : g45.all p=true := by decide
def g46 : List Nat := [699, 700, 702, 703, 705, 706, 708, 711]
theorem t46 : g46.all p=true := by decide
def g47 : List Nat := [714, 716, 717]
theorem t47 : g47.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38 ++ g39 ++ g40 ++ g41 ++ g42 ++ g43 ++ g44 ++ g45 ++ g46 ++ g47
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39,t40,t41,t42,t43,t44,t45,t46,t47]
#print axioms ok
end SevenProof.SerialCore126
