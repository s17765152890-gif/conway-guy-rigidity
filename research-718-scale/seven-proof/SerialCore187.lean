import MaskPilot
namespace SevenProof.SerialCore187
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 550, 570, 581, 587, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000040000400820c0000000000000000000000000000004000000000000000000000000000020000200410600000000000000000000000000000020000000000000000000000010000100209302087106187000000000000000000010000100208300000000000000000080000801049810438830c38000000000000000000080000801041800000000000000000400824c0825c49a7dc18e3cc38e180000000040000400824c0821c41861c0000000000020041260410e24d3ee0c71e61c70c000000002000020041260410e20c30e0000000000010020971269f726bff36fbf71e79e71c304001002093020971269f70638f30e3860000008010438934fb931e79f7dfb8f3cf38e182000801049810438934fb831c79871c3000000400821c49affcdbffdfffffdffef9cf3cf186480825c49a7dc9affcdbefdc79e79c70c1000410e24c79e7dffeffcfbefff7ce79e78c3240410e24d3ee0c79e6df7ee3cf3ce386080020871263cf3ffffffffff7fffff7df3c679e32497126bff36fff77ffff7ffbe73cf3c6192020971e79ff3effffffbff7ffbef9e33c71924b8831e79b7dfb8f3efbffdf39e79e30c9010438f3cff9f7fffffffffffdffffd9e78c93de498f3cdffffdffffdfffffdf7cf19e78c925c49affcfbfffdfffffffeffdf7cf3c608e924c71e63cfbefff7ce7dffefbe78cf1c6492e20c79e7df7feffffffff7fffbe7feb24749263cf31e7df7fffff7ffff7ffff679e324f79263cf37ffff7fffffffffffdf3fe79e3841012618f3cf39f7ffbef9e3bf7db3cf1823a4931c798f3efbffdffbfffffef9ff3cf1d2080930c79e79cfbffdffffddffed9ffac91d2498f3cc79f7dfffffdffffffffff9e78c91c2080020c38e79e78efdf6cf3c60ef9648e104049863cf3ce7dffefbe7fefff7cf3c648e104001061c73cf3c77efb67feb277cb247482024c31e79e73efff7fffff7ffb67feb247082004000001871c33c7183be592384103241002000830e39e79e3bf7df3cf193be5923841002000000c38e19e38c1df2c91d208192080100041871cf3cf1dfbed9ffac9df2c91d20801000000000000e18608e1040c904008000080000000061c70cf1c60ef9648e1040c9040080000000000070c304708206482004000040000000030e38678e3077cb24748206482004000000000000000003041002000020000000000000000000386182384103241002000020000000000000000018208010000100000000000000000001c30c11c2081920801000010000000000000000000000008000000000000000000000000000000c104008000080000000000000000000000000000400000000000000000000000000000060820040000400000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4478 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4478 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [2, 3, 9, 22, 28, 34, 35, 40]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [41, 42, 45, 46, 51, 52, 53, 57]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [58, 59, 62, 63, 65, 66, 68, 69]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [71, 72, 74, 78, 79, 80, 82, 83]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [84, 85, 86, 89, 90, 91, 96, 97]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [102, 103, 109, 115, 126, 159, 176, 182]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [183, 194, 196, 199, 200, 202, 203, 205]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [206, 207, 211, 213, 214, 216, 217, 219]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [220, 222, 223, 226, 227, 228, 233, 234]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [239, 240, 243, 244, 245, 250, 251, 257]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [263, 287, 307, 327, 330, 331, 336, 337]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [342, 343, 344, 347, 348, 350, 351, 353]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [354, 359, 364, 365, 367, 368, 370, 371]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [374, 375, 376, 381, 382, 387, 388, 391]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [411, 461, 467, 468, 478, 479, 484, 485]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [490, 491, 492, 496, 497, 498, 499, 501]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [502, 503, 504, 505, 507, 508, 509, 511]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [512, 513, 515, 516, 518, 519, 522, 523]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [524, 525, 528, 529, 530, 535, 536, 541]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [542, 547, 548, 552, 553, 559, 572, 578]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [584, 585, 591, 596, 603, 609, 612, 615]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [616, 621, 622, 627, 628, 629, 632, 633]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [634, 635, 636, 638, 639, 640, 644, 646]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [647, 649, 650, 652, 653, 655, 656, 659]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [660, 661, 665, 666, 667, 672, 673, 676]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [677, 678, 683, 684, 690, 696, 709]
theorem t25 : g25.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25]
#print axioms ok
end SevenProof.SerialCore187
