import MaskPilot
namespace SevenProof.SerialCore205
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 570, 581, 587, 590, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000400824c00000000000000000000000000000040000000000000000000000000000000002004126000000000000000000000000000000200000000000000000000000000000000010020971269b70000000000000000000000001002093000000000000000000000000000080104b8934db80000000000000000000000008010498000000000000000000000000000400825c49affcdbefd8000000000000000000400825c49a6dc000000000000000000000000412e24d7fe6df7ec000000000000000000200412e24d36e0000000000000000000000002097126bff37ffff7fff640000000000001002097126bff36fbf600000000000000000010020975ff9bffffbfffb2000000000000000104b8935ff9b7dfb000000000000000000080104baffcdffffdfffffffed900000000000825c49affcdffffdfffd90000000000000400825c49afffffeffffffff6c80000000000000824d7fe6ffffefffec8000000000000000412e24d7fffff7ffffffffff7db24000000004126bff37ffff7fffffffb6400000000002097126bff37ffffffffffffbed920000000000001269bffffbfffffffdb2000000000000020935ff9bffffffffffffdffffd964800000000934dffffdffffffffffdf6c9000000001049affcdffffdfffffffeffffecb2400000000000024dbeffffffffffefb64800000000000049a6ffffeffffffff7ffff67feb24100000000126df7ffffffffff7ffff65920000000024d37ffff7ffffffffffffb3ff5920800000000000009b7fffffffbffffb2c90000000000000936fbffffffffffffd9ffac91d20800000000004dbfffffffdffffd9ffac9040000000049b7dffffffffffdfffffd648e90400000000000000026fffeffffecffd6482000000000000026dfffffffefffffeb247482004000000000000137fff7ffff67feb2474820000000000136ffffffff7ffff67feba410020000000000000000001bf7db3ff5923a4100000000000000009bfffbffffb3ff5d208010000000000000000000dfbed9ffac91d2080100000000000004dfffdffffd9ffac91d208000000000000000000000000ed9648e9040080000000000000000006fdf6cffd648e90400000000000000000000000076cb24748200400000000000000000037efb67feb24748200400000000000000000000000000032410020000000000000000000000003b65923a4100200000000000000000000000000019208010000000000000000000000001db2c91d2080100000000000000000000000000000000008000000000000000000000000000000c904008000000000000000000000000000000000400000000000000000000000000000064820040000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4518 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4518 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [22, 28, 31, 34, 35, 37, 38, 40]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [41, 42, 43, 44, 45, 46, 47, 48]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [49, 50, 51, 52, 53, 54, 55, 56]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [57, 58, 59, 60, 61, 62, 63, 64]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [65, 66, 67, 68, 69, 70, 71, 72]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [73, 74, 75, 76, 77, 78, 79, 80]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [81, 82, 83, 84, 85, 86, 87, 88]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [89, 90, 91, 93, 94, 96, 97, 100]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [102, 103, 106, 126, 159, 179, 182, 183]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [194, 196, 199, 200, 202, 203, 205, 206]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [207, 208, 209, 211, 212, 213, 214, 215]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [216, 217, 218, 219, 220, 221, 222, 223]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [224, 225, 226, 227, 228, 229, 230, 231]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [232, 233, 234, 235, 236, 237, 238, 239]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [240, 241, 242, 243, 244, 245, 247, 248]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [250, 251, 254, 257, 263, 307, 327, 330]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [331, 333, 336, 337, 339, 340, 342, 343]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [344, 345, 346, 347, 348, 349, 350, 351]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [352, 353, 354, 355, 356, 357, 358, 359]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [360, 361, 362, 363, 364, 365, 366, 367]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [368, 369, 370, 371, 372, 373, 374, 375]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [376, 378, 379, 381, 382, 385, 387, 388]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [391, 411, 464, 467, 468, 479, 481, 484]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [485, 487, 488, 490, 491, 492, 493, 494]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [496, 497, 498, 499, 500, 501, 502, 503]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [504, 505, 506, 507, 508, 509, 511, 512]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [513, 514, 515, 516, 517, 518, 519, 520]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [521, 522, 523, 524, 525, 526, 527, 528]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [529, 530, 531, 532, 533, 534, 535, 536]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [537, 538, 539, 540, 541, 542, 543, 544]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [545, 546, 547, 548, 549, 552, 553, 556]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [559, 612, 615, 616, 618, 621, 622, 624]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [625, 627, 628, 629, 630, 631, 632, 633]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [634, 635, 636, 637, 638, 639, 640, 641]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [642, 643, 644, 645, 646, 647, 648, 649]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [650, 651, 652, 653, 654, 655, 656, 657]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [658, 659, 660, 661, 662, 663, 664, 665]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [666, 667, 668, 669, 670, 671, 672, 673]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [674, 675, 676, 677, 678, 680, 681, 683]
theorem t38 : g38.all p=true := by decide
def g39 : List Nat := [684, 687, 690, 696]
theorem t39 : g39.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38 ++ g39
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39]
#print axioms ok
end SevenProof.SerialCore205
