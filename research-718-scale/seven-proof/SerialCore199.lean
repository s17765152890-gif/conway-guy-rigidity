import MaskPilot
namespace SevenProof.SerialCore199
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 550, 581, 587, 590, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000040000400824c00000000000000000000000000000040000000000000000000000000000200000004126000000000000000000000000000000200000000000000000000000100001002093020971269b7000000000000000000010000100209300000000000000000080000001049810020934db8000000000000000000080000001049800000000000000000400824c0825c49a7dc9affcdbefd80000000040000400824c0825c49a6dc0000000000000041260400824d3ee4c49a6df7ec000000002000000041260000824d36e0000000000000020971269f726bff36fff77ffff7fff64001002093020971269f726bff36fbf60000000010020934fb931269f7ffbbf36fbfffb2000001049800020934db801269b7dfb000000000801049affcdbffdfffffdffffdfffffffed90825c49a7dc9affcdbffddffffdfffd9000400824c49a7dffeffcdbfffffeffdfffff6c8000824d36e0049a6df7ec24dbefffec800000412624d3fffff7ffffffffffffffffffff7db6526bff36fff77ffff7ffff7fffffffb6420971269ff36fffffffff7ffffffffffffbed92001269b7dfb0936fbfffb29b7ffffdb200020934df9b7fffffffffffffffffffffdffffd96db4dffffdffffdfffffffffffffffdf6d949affcdbfffdfffffffffffffffffeffdf6cb240024dbefffeca6dfffff6ca6fffefb6480049a6df7feffffffffffffffffff7fffb67feb2536df7fffffffffffffff7ffff7ffff65b6d37ffff7fffffffffffffffffffffdb3f6592080009b7ffffdb29bfffbed921bf7db2c9000936fbffffffffffffdffffffffed9ff2c91d2084dbfffffffdffffdffffddffed9ffac94db7dffffffffffffffffffffdfffff9648c9040000026fffefb6486fdf6cb2400ed9648200026dfffff7feffffffb67fefff7cb24648200400137fff7ffff77ffb67feb277cb247482136ffffffff7ffff7fffff7ffb67feb241002000000001bf7db2c9003b65920800032410000009bfffbed9fbbffdf2c9193be5920801000000000dfbed9ffac9df2c91d20819208010004dfffdffffddffed9ffac9df2c91d20800000000000000ed964820000c90400000008000000006fdf6cb2464ef964820040c9040000000000000076cb24748206482004000040000000037efb67feb277cb247482064820040000000000000000032410000000200000000000000000003b6592080103241000000020000000000000000019208010000100000000000000000001db2c91d2081920801000010000000000000000000000008000000000000000000000000000000c904000000080000000000000000000000000000400000000000000000000000000000064820040000400000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4498 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4498 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [11, 14, 17, 18, 20, 22, 23, 26]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [42, 48, 51, 54, 55, 57, 58, 60]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [61, 62, 63, 64, 65, 66, 67, 68]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [69, 70, 71, 73, 74, 76, 77, 80]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [82, 83, 86, 89, 95, 106, 179, 196]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [199, 202, 203, 214, 216, 219, 220, 222]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [223, 225, 227, 228, 231, 234, 237, 243]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [307, 327, 347, 350, 351, 353, 356, 359]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [362, 365, 367, 368, 371, 391, 481, 484]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [487, 488, 495, 498, 499, 501, 504, 505]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [507, 508, 511, 512, 513, 514, 516, 517]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [518, 519, 520, 521, 522, 523, 524, 525]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [526, 527, 528, 529, 530, 532, 533, 536]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [539, 561, 564, 567, 568, 572, 573, 576]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [598, 601, 604, 605, 607, 608, 610, 611]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [612, 613, 616, 623, 629, 632, 635, 636]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [638, 641, 642, 644, 645, 647, 648, 649]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [650, 651, 652, 653, 654, 655, 656, 657]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [658, 660, 661, 663, 664, 667, 670, 676]
theorem t18 : g18.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18]
#print axioms ok
end SevenProof.SerialCore199
