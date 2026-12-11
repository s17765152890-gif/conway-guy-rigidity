import MaskPilot
namespace SevenProof.SerialCore194
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 550, 570, 587, 590, 593, 594]
def d : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000010000100009300000000000000000000000000000010000000000000000000000000000080000800049800000000000000000000000000000080000000000000000000000040000400024c0024c0126dc000000000000000000040000400024c000000000000000002000020001260412600936e0000000000000000000200002000126000000000000000001000093000930249b7049b704dbf600000000100001000093000930049b7000000000000800049810498124db934db826dfb00000000080000800049800498024db800000000000400024c0926dc926dc9b6fd936fd937fd9000400024c0024c0126dc126dc136fd800000200412604936e4d36e4db7eedf7ec9bfec80020001260012600936e0936e09b7ec0000010020930249b726dbf66dbf76fff64dff64dfb6400930049b7049b704dbf64dbf64dff640010498934db936dfbb7dfbb7fffbfffb26fdb200498024db824db826dfb26dfb26ffb2000824c49a6dc9b6fddbffddbfffdfffd937ed9076cd0126dc136fd936fd937fd937fd937ed90024d37e6df7eedfffeffffeffffffff6c83b6680936e09b7ec9b7ec9bfec9bfec9bf6c801269bf36fbf76ffff7ffff7fffffffb641db34059b704dbf64dff64dff64dff64dfb641db34049b7dffbffffbfffffffdffffdffbed9202cdb826dfb26ffb26ffb26ffb26fdb20ed9a024dbeffdffffdfffffffeffffeffdf6c90166dc136fd937fd937fd937fd937ed9076cd0166dc136ffffffff7ffff7fffb77efb67ecb24009b7ec9bfec9bfec9bf6c9bf6c83b6480b36e09b7fffffffbffffbfffdbbf7db3f6592004dbf64dff64dff64dfb64dfb641db24059b704dbf64dfffdfffeddffeddfb6c9db2c9192080026ffb26fdb26fdb20ed920ed9200c90026dfb26fffeffff6efdf6efdb64ed9648c90400137fd937ed937ed9076c9076c9006480136fd937fd937ffb77edb37edb276c9206482004000001bf6c83b6483b64803240032400020009bfec9bf7dbbf6d93b6593b64903241002000000dfb641db241db2401920019200010004dff64dfb64dfb6c9db249db2481920001000000000000ed9200c9000c90000800008000000006fdb20ed964ed9240c9040c9000080000000000076c900648006480004000040000000037ed9076c9076c9206480064800040000000000000000032400020000200000000000000000003b6480324103240002000020000000000000000019200010000100000000000000000001db240192001920001000010000000000000000000000008000000000000000000000000000000c900008000080000000000000000000000000000400000000000000000000000000000064800040000400000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4487 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4487 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [5, 8, 9, 11, 12, 15, 25, 28]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [29, 31, 32, 35, 42, 45, 48, 49]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [51, 52, 53, 54, 55, 59, 62, 65]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [66, 69, 71, 72, 73, 74, 75, 76]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [77, 79, 80, 82, 83, 86, 89, 95]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [106, 126, 159, 179, 190, 196, 199, 202]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [203, 205, 206, 208, 209, 210, 211, 212]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [213, 214, 216, 219, 220, 223, 226, 230]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [231, 232, 233, 234, 236, 237, 240, 243]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [250, 253, 254, 256, 257, 260, 270, 273]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [274, 276, 277, 280, 290, 293, 294, 296]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [297, 300, 310, 313, 314, 316, 317, 320]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [327, 330, 333, 334, 336, 337, 338, 339]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [340, 344, 347, 350, 351, 354, 356, 357]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [358, 359, 360, 361, 362, 364, 367, 368]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [371, 374, 378, 379, 380, 381, 382, 384]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [385, 388, 391, 424, 444, 461, 464, 468]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [475, 481, 484, 487, 488, 495, 498, 499]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [501, 504, 505, 507, 508, 511, 512, 513]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [514, 515, 516, 517, 518, 519, 521, 522]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [525, 528, 535, 538, 539, 541, 542, 545]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [555, 558, 559, 561, 562, 565, 575, 578]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [579, 582, 585, 595, 598, 599, 601, 602]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [605, 612, 615, 618, 619, 621, 622, 623]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [624, 625, 629, 632, 635, 636, 638, 639]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [641, 642, 643, 644, 645, 646, 647, 649]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [652, 653, 656, 659, 663, 664, 665, 666]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [667, 669, 670, 673, 676, 709]
theorem t27 : g27.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27]
#print axioms ok
end SevenProof.SerialCore194
