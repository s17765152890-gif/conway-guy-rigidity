import MaskPilot
namespace SevenProof.SerialCore195
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 550, 570, 587, 592, 593, 594]
def d : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000010000100008700000000000000000000000000000010000000000000000000000000000080000800043800000000000000000000000000000080000000000000000000000040000400025c0021c010e7c000000000000000000040000400021c0000000000000000020000200012e0410e00873e000000000000000000020000200010e00000000000000000100009700097024bff0439f01cfbe000000001000010000970008700439f00000000000080004b810438125ff871cf80e7df0000000008000080004b800438021cf800000000000400025c092ffc92ffc3ffff873ef81f7df000400025c0025c012ffc10e7c073ef800000200410e0497fe5c73e1ffffe7df7c0fbef800200012e0010e0097fe0873e039f7c000001002087024bff2ffffefffff3ffffc7df7c0fbe70097004bff04bff05fffe1cfbe07df7c0010438971cf97ffffff7df9fffffbefbe07df380438025ff821cf82ffff0e7df03efbe000821c4b8e7c3fffffffffffffffdffffc3ef9c07de112ffc17fff97fff87ffff1f7df03ef9c025c73effdf7ffffffffbffefffffdf7ce03ef08873e0bfffc39f7c3ffff8fbef81f7ce010e39f7fefbf3ffffffffff7ffffeffff41f78443df05fffe1ffffdffffc7ffff0fbe701f7844bff7dfffeffffffffffdfff7fffbef9c221ef80e7df0ffffe3efbe3ffff87df380fbc221cfbeffff7ffdffffffffffbfffdf7fe910f7c073ef87ffff1ffffdffffc3fffd07de110f7c17fffbfffff7fffffffffe7efbff7ce384039f7c0fbef8ffffe1f7ce1fffe83e70887be039f7dfffffbffefffffffff7dffbe71d201cfbe07df7c7ffff0ffff4ffff41ffa443df01cfbe1ffffdfffffffffffffffe1f38e91c208003efbe07df387fffa0f9c20ffd200e100e7df03efbefffffcfdf7ffffff4f9c748e104001f7df03ef9c3fffd07fe907fe900748073ef81f7df1ffffe7ffffbffffa7fe9207082004000001f7ce03e7083ff480384003a40002000fbef81f7df3ffffc3e71d3ff4903841002000000fbe701f3841ffa401d2001d200010007df7c0fbe70ffffe1ffa49ffa481d20001000000000000f9c200e1000e90000800008000000007df380f9c70ffd240e1040e900008000000000007ce10070800748000400004000000003ef9c07ce107fe9207480074800040000000000000000038400020000200000000000000000003e7080384103a4000200002000000000000000001c200010000100000000000000000001f38401c2001d20001000010000000000000000000000008000000000000000000000000000000e100008000080000000000000000000000000000400000000000000000000000000000070800040000400000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4489 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4489 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [3, 9, 10, 11, 31, 32, 33, 34]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [40, 46, 47, 51, 52, 53, 54, 55]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [56, 57, 63, 68, 69, 70, 71, 73]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [74, 75, 77, 78, 79, 80, 84, 85]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [91, 97, 114, 128, 171, 188, 194, 205]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [207, 208, 210, 211, 212, 214, 215, 216]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [217, 222, 228, 229, 230, 231, 232, 233]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [234, 238, 239, 245, 251, 252, 253, 254]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [274, 275, 276, 296, 316, 317, 318, 319]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [336, 338, 339, 340, 341, 342, 348, 353]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [354, 355, 356, 358, 359, 360, 362, 363]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [364, 365, 370, 376, 377, 378, 379, 380]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [382, 399, 422, 465, 466, 473, 479, 490]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [496, 497, 501, 502, 503, 507, 508, 509]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [512, 513, 514, 515, 516, 517, 518, 519]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [523, 524, 530, 536, 537, 538, 539, 540]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [541, 547, 553, 559, 560, 561, 582, 583]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [584, 596, 597, 601, 602, 603, 604, 621]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [623, 624, 625, 626, 627, 633, 634, 638]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [639, 640, 641, 643, 644, 645, 647, 648]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [649, 650, 655, 661, 662, 663, 664, 665]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [666, 667, 671, 672, 678, 684, 707]
theorem t21 : g21.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21]
#print axioms ok
end SevenProof.SerialCore195
