import MaskPilot
namespace SevenProof.SerialCore151
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 581, 587, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000400000000040000400820c0000000000000000000000000000004000000000000000000200000000020000000410600000000000000000000000000000020001000000000100001002093000100208302087106187000000000100000000010000100208300000000800000010498000001041810020830c380000000008000000000800040010418824c000400820c0825c49a6dc821c49871c18e3cc38e58000400824c000400820c0821c41a61c000041060400824d36e400824c38e0c41861c72c000000412600100041062083820d71e69b720871261c726bff36fff663cf36e3d71e79e73cb3420971269b720871061c70638f34fb96020930e3931269b7ffb31269f71eb8f30e39e59a00020934db820e0831c79871e9affcfbffd98f3cdb9f5dffffdfffdf79f7dffafdcf3df59e79c9affcdbffd98e3cc38f5c79e7dffecd49a7dcfaefcdbffffefbcdbeffd7ee79cf2cf34e0049a6df7ee1c7863cf3ee7d7fffff7fff7de7df7feffffffffffbe7befff7ffff67bef34f7d77ffff7fff75e79f73ebff3efffffbef36ffff7ffff7ffffdf3df7ffbffdfb3d679a79cb0936fbffdfb8f1e79f7dffbfffffffffefbefbffffffffffffdf7df5fffffdfffdd7de79cfbfdfffffdfefbcfbfffdffffdfffff7df7dffffffffffffefbe78ffdffefff6cacd3ce7966a6dffefff7fe3cfbefffffffffffff7df7dfffff7ffff7fffbe7beff7fffff7fbe73cf7d77fff7fffff5f7df7ffffffffffffbefbeffffffffffbff7df3cf1e3bf7ffbed921a73cb3cd79bf7ffbffdf79f7ffffdffffdfffed9efbffffef9ffaf9df3cf5dfffdffffdd7de59efbcdffffdffefbcfbfffffffffeffdf7cf7dfffdfffffd7cef9e78c3c70efdf6cb2400e59e69e73cefd7fefb67befffffb67eebe77cb2566fff7cf3c75e38678e337ffb67feb273cf35f79e77ebff7df3df7fff7ffff75f3b679e337ffbe7feb2f1c33c71820e083b659208000b34f38e19e3af1df2c919bffdb2c91938e192080d3be59e38c1c70c11c209db2c91d20859a79cf3cf1d78ed9e78cdffed9ffac9c70c91c209db2cf1d60838208c104001000c90400000069c70c30460e386482004ed964820040c104000070cb04708206082004000648200400034e38678e3071c324708276cb2474820608200400064823041000400020000000002000000000386182080103041000000324100000002000000018208010000100000000010000000001c30c11c2081820801000192080100001000000000100008000000000000000000000000000000c104000000080000000008000000000000000000400000000000000000000000000000060820040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4418 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4418 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [2, 3, 8, 9, 11, 14, 15, 18]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [20, 22, 23, 26, 29, 42, 55, 66]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [67, 68, 73, 74, 80, 86, 139, 145]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [151, 157, 179, 199, 216, 222, 223, 228]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [234, 243, 267, 276, 282, 283, 287, 288]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [293, 294, 299, 305, 307, 311, 327, 351]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [353, 359, 365, 371, 424, 430, 436, 442]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [484, 495, 501, 507, 508, 513, 514, 519]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [520, 521, 526, 527, 528, 532, 539, 552]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [558, 561, 564, 565, 567, 568, 571, 572]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [573, 576, 578, 579, 583, 584, 589, 595]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [596, 601, 602, 605, 607, 612, 613, 616]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [623, 636, 649, 655, 660, 661, 667, 689]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [709]
theorem t13 : g13.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13]
#print axioms ok
end SevenProof.SerialCore151
