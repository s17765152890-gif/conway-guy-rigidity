import MaskPilot
namespace SevenProof.SerialCore278
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 550, 570, 587, 590, 593, 594]
def d : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000010000100009300000000000000000000000000000010000000000000000000000000000000000001000000000000000000000000000008000080004980000000000000000040000400024c0824c0126dc000000000000000000040000400024c000000000000000000000000040000400024c000000000000000002000020001260412600936e000000000001000093020930249b7269b704dbf600000000100001000093020930049b700000000000000100001000093000930049b7000000000000800049810498124db934db826dfb000000400824c0926dc9a7dc9b6fddbefd937fd9000400024c0824c0926dc9a6dc136fd800000000400024c0024c0126dc126dc136fd800000200412604936e4d36e4db7eedf7ec9bfec80020931269f726dff76fff76ffff7fff64dfb6420930249b7269b726dbf76fbf64dff640010000930049b7049b704dbf64dbf64dff640010498934db936dfbb7dfbb7fffbfffb26fdb21049a7fcdbffddbfffdffffdfffffffed90f6cd49a6dc9b6fddbefddbfffdfffd937ed90024c0126dc136fd936fd937fd937fd937ed90024d37e6df7eedfffeffffeffffffff6c87b66a4d36ffff7ffff7ffffffffffffbff7db25279bf36fbf76ffff7ffff7fffffffb641db34049b704dbf64dff64dff64dff64dfb641db34049b7dffbffffbfffffffdffffdffbed9293cdf9b7dffffffffffffffffffffdf6cfd9e4a4dbeffdffffdfffffffeffffeffdf6c90166dc136fd937fd937fd937fd937ed9076c90166dc136ffffffff7ffff7fffb77efb67ecf2526df7fefffffffffffff7ffff7fffb6592b36f09b7fffffffbffffbfffdbbf7db3f6592004dbf64dff64dff64dfb64dfb641db240192004dbf64dfffdfffeddfbeddfb6c9db2c959b784dbfffffffdffffdfffeddffed9ff2c90426dfb26fffeffff6efdf6efdb64ed9648c90400137fd937ed937ed9076c9076c900648000400137fd937efb77edb276cb276c9206482136fd937fff7fffb77ffb77fdb277cb2464820009bfec9bf7dbbf6d93b6593b64903241002000000dfb641db241db240192001920001000000000dfb641db2c9db2481920819200010004dff64dfbeddfb6c9df2c9db24819208010000006fdb20ed964ed9240c9040c9000080000000000076c900648006480004000040000000000000076c900648206480004000040000000037ed9076cb276c920648206480004000000000003b64803241032400020000200000000000000000192000100001000000000000000000000000019200010000100000000000000000001db24019208192000100001000000000000000000c9000080000800000000000000000000000000004000000000000000000000000000000000000400000000000000000000000000000064800040000400000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4635 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4635 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [42, 48, 51, 54, 55, 62, 65, 66]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [71, 72, 74, 75, 77, 79, 80, 82]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [83, 86, 89, 95, 106, 126, 159, 179]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [190, 196, 199, 202, 203, 205, 206, 208]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [209, 210, 211, 212, 213, 214, 216, 219]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [220, 223, 226, 230, 231, 232, 233, 234]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [236, 237, 240, 243, 250, 253, 254, 256]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [257, 260, 270, 273, 274, 276, 277, 280]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [290, 293, 294, 296, 297, 300, 310, 313]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [314, 316, 317, 320, 327, 330, 333, 334]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [336, 337, 338, 339, 340, 344, 347, 350]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [351, 353, 354, 356, 357, 358, 359, 360]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [361, 362, 364, 367, 368, 371, 374, 378]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [379, 380, 381, 382, 384, 385, 388, 391]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [424, 444, 461, 464, 468, 475, 481, 484]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [487, 488, 495, 498, 499, 504, 505, 507]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [508, 512, 513, 515, 516, 519, 522, 528]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [539, 612, 629, 632, 635, 636, 638, 641]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [642, 644, 645, 647, 649, 652, 653, 656]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [659, 664, 665, 666, 667, 669, 670, 673]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [676, 709]
theorem t20 : g20.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20]
#print axioms ok
end SevenProof.SerialCore278
