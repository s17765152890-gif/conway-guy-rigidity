import MaskPilot
namespace SevenProof.SerialCore324
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [550, 570, 581, 587, 590, 593, 594]
def d : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000100209300000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000400824c0825c49a6dc000000000000000000040000400824c00000000000000000000000000000040000000000000000000000000000000000000000000000000000000001002093020971269f726bff36fbf600000000100001002093020971269b700000000000000000001000010020930000000000000000000000000000000000000000000000000000400825c49a7dc9affcdbffddffffdfffd9000400824c0825c49a7dc9affcdbefd80000000040000400824c0825c49a6dc0000000000000000000000000000000000000000000000002097126bff36fff77ffff7ffff7fffffffb6420971269f726bff36fff77ffff7fff64001002093020971269f726bff36fbf60000000000000000000000000000000000000000000001049affcdffffdffffdfffffffffffffffdf6dd49affcdbffddffffdffffdfffffffed90825c49a7dc9affcdbffddffffdfffd90000000000000000000000000000000000000000000024d37ffff7ffffffffffffffffffff7ffff67bff37ffff7ffff7fffffffffffffff7db7526bff36fff77ffff7ffff7fffffffb64000000000000000000000000000000000000000000049b7dfffffffffffffffdffffdffffd9ffbcdffffdffffffffffffffffffffdffffd9effcdffffdffffdfffffffffffffffdf6c90000000000000000000000000000000000000000000136ffffffff7ffff7ffff77ffb67feb2576df7fffffffffffffff7ffff7ffff67fef37ffff7ffffffffffffffffffff7ffff6592000000000000000000000000000000000000000000004dfffdffffddffed9ffac9df2c91d2084dbfffffffdffffdffffddffed9ffac95db7dfffffffffffffffdffffdffffd9ffac90400000000000000000000000000000000000000000000037efb67feb277cb2474820648200400137fff7ffff77ffb67feb277cb247482136ffffffff7ffff7ffff77ffb67feb2474820000000000000000000000000000000000000000000000001db2c91d208192080100001000000000dfbed9ffac9df2c91d20819208010004dfffdffffddffed9ffac9df2c91d208010000000000000000000000000000000000000000000000000000648200400004000000000000000000076cb24748206482004000040000000037efb67feb277cb24748206482004000000000000000000000000000000000000000000000000000000000100000000000000000000000000000019208010000100000000000000000001db2c91d20819208010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000064820040000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4783 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4783 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [42, 62, 65, 66, 71, 82, 83, 86]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [106, 126, 190, 196, 199, 202, 203, 205]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [206, 208, 209, 210, 211, 212, 213, 214]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [215, 216, 217, 218, 219, 220, 221, 222]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [223, 224, 225, 226, 227, 228, 229, 230]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [231, 232, 233, 234, 235, 236, 237, 238]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [239, 240, 241, 242, 243, 244, 245, 246]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [247, 248, 249, 250, 251, 252, 253, 254]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [255, 256, 257, 258, 259, 260, 261, 262]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [263, 264, 265, 266, 267, 268, 269, 270]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [271, 272, 273, 274, 275, 276, 277, 278]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [279, 280, 281, 282, 283, 284, 286, 287]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [288, 289, 290, 291, 292, 293, 294, 295]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [296, 297, 298, 299, 300, 301, 302, 303]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [304, 305, 306, 307, 308, 309, 310, 311]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [312, 313, 314, 315, 316, 317, 318, 319]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [320, 321, 322, 323, 324, 325, 326, 327]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [328, 329, 330, 331, 332, 333, 334, 335]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [336, 337, 338, 339, 340, 341, 342, 343]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [344, 345, 346, 347, 348, 349, 350, 351]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [352, 353, 354, 355, 356, 357, 358, 359]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [360, 361, 362, 363, 364, 365, 366, 367]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [368, 369, 370, 371, 372, 373, 374, 375]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [376, 377, 378, 379, 380, 381, 382, 384]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [385, 388, 391, 424, 444, 464, 468, 481]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [484, 487, 488, 499, 501, 504, 505, 507]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [508, 512, 516, 519, 522, 528, 612, 632]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [635, 636, 647, 652, 653, 656, 676]
theorem t27 : g27.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27]
#print axioms ok
end SevenProof.SerialCore324
