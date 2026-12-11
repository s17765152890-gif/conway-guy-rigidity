import MaskPilot
namespace SevenProof.SerialCore299
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 550, 570, 581, 587, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000001000010020830000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000040000400824c000400824c0821c41861c000000000400000000040000400820c0000000000000000000000000000004000000000000000000000000000000001000010020930001002093020971269b720871269f70638f30e39600010020930001002093020871061870000000001000000000100001002083000000000000000000000040000400824c0825c49a6dc821c49a7dc9affcdbffd98f3cdbefdc79e79cf2cd0825c49a6dc821c49a7dc18e3cc38e58000400824c000400824c0821c41861c0000000000000001002093020871269f726bff36fff663cf36fff77ffff7fff75e7df7ffbf73cf7d679f726bff36fff663cf36fbf71e79e73cb3420971269b720871269f70638f30e3860000000000400821c49a7dc18f3cdbffddffffdfffdd79f7dffffdfffffffefdcfbffdffffd9efbcdbffddffffdfffdd79f7dffefdcf3df59e7dc9affcdbffd98f3cdbefdc79e79c70c1000000020871063cf36fbf71e7df7ffff7fffffffbe73effffffff7ffff7ffff77ffff7fff75f7df7ffff7fffffffbf73efff7ffff67bef36fff77ffff7fff75e7df7ffbe73cf3c61820000010418e3cc79f7dffef9cfbfffffffdffffdf7df5dfffdffffddffffdffffdfffffffef9cfbfffffffdffffdffffddffffdfffdd7df7dffffdfffffffef9cfbffdf7cf19e38c1040000020c31e79e73efff7df3d77fff7ffff77ffb67bef37ffff7ffbe77effffffff7ffff7df7d77fff7ffff77ffff7ffff7fffffffbe73effffffff7ffff7df3c77efb679e3047082000000041871cf3cf1dfbed9e78cdffed9ffac9df3cd7de79dfbffdf7cf5dfffdffffddffed9efbcdffffdffef9dfbfffffffdffffdf7cf5dfffdffffddffed9e78c1df2c91c20801000000000030e38678e3077cb24708276cb2474821669e73cf3c77efb679e337ffb67feb277cf35f79e77efff7df3d77fff7ffff77ffb679e337ffb67feb277cb247082064820040000000000000001c30c11c208192080100019208010000d38e19e38c1df2c91c209db2c91d20859a79cf3cf1dfbed9e78cdffed9ffac9df2c91c209db2c91d2081920801000010000000000000000000000608200400004000000000400000000070c304708206482004000648200400034e38678e3077cb24708276cb2474820648200400064820040000400000000000000000000000000000000100000000000000000000000000000018208010000100000000010000000001c30c11c20819208010001920801000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000060820040000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4703 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4703 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [2, 3, 9, 42, 62, 82, 86, 106]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [122, 126, 128, 134, 140, 146, 166, 199]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [205, 206, 210, 211, 217, 230, 236, 242]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [243, 248, 249, 250, 253, 254, 259, 260]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [261, 265, 266, 267, 270, 271, 272, 273]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [274, 276, 277, 278, 279, 280, 282, 283]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [284, 286, 287, 288, 289, 290, 291, 292]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [293, 294, 295, 296, 297, 298, 299, 300]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [301, 302, 303, 304, 305, 307, 308, 309]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [310, 311, 314, 315, 316, 317, 320, 321]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [322, 327, 328, 333, 334, 339, 340, 344]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [345, 351, 364, 370, 376, 377, 382, 384]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [388, 404, 424, 428, 441, 444, 447, 448]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [453, 459, 464, 465, 468, 488, 501, 507]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [508, 512, 519, 552, 572, 578, 584, 596]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [612, 632, 636, 656, 676, 709, 715, 716]
theorem t15 : g15.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15]
#print axioms ok
end SevenProof.SerialCore299
