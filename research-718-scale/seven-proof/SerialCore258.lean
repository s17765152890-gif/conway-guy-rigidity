import MaskPilot
namespace SevenProof.SerialCore258
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 570, 587, 592, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000010000000000000010000870000000000000000000000000000001000000000000000000000000000000000000100000000000000000008000000000000008000438000000000000400021c00000000400821c010e7c000000000400000000000000400021c000000000000000400000000000000400021c000000000000200010e00000000200410e00873e000000100208700439f00000208710e39f01cfbe000100008700000000100208710439f000000000100008700000000100008700439f00000008010438021cf8000010438871cf90e7df0000821c438e7c073ef8010438e7dcfbef81f7df0821c010e7c00000821c438e7dc73ef8000400021c010e7c00400021c410e7c873ef8000410e21c73e039f7c00021c73ee7df7dcfbef8410e39f73efbe07df7e21c73efbff7df7c2fbf70e39f01cfbe00010e39f73efbff7df7c008700439f01cfbe08710439f71cfbee7df7c00871cfb9f7df03efbf10439f7dffbefbff7dfb871cfbeffdf7df0bffdfb9f7df7fffbef9c3fefdcfbef81f7df8021cfbeffdf7fffbefdc10e7c073ef81f7df0e7dc73effdf7dffbefdc10e7df7fefbef85f7efdc73efbfffdf7cefff7ee7df7dfffeffe70ffff7fefbeffff7ff3873ffbff7df7c0fbf7e439f7dfffeffff7dfbf41cfbe07df7c0fbf7cfbff7dfffefbe77dfbf41cfbeffff7df387fdfbff7df7fffbff9c3fffdffbefbeffdfffe1cffeffff7df7fefdff0e7df7fffbef9c17efdf73efbfffdf7fef9f7ef81f7df03ef9c17efdf7fffbfffdf7ce13f7ef81f7df7feffe70e7ff7fffbefbff7fff873ffbfffdf7df3bf7ffb9f7dfffefbe71dfbf7d0fbefbff7df3841dfbeffdf7dffbe71df387df7c0fbe701f3841dfbeffff7dffbef9c200fdf7c0fbef9dfbfe1cfbeffff7df7cefdffe87df7dffbef9c70efdf7fefbeffdf7ce1047efbe07df7cef9c70801f7df3bef9c77ce1047083ef9c07ce10070801f7df7fefbe77ce3840003ef9c07ce3877efa1f7df7fefbe71c23f7df03efbe77ce38410fbef9df7df3be71c20001f7ce03e71c238410000fbe709f38411c20001001f38401c200010000fbe71df38e11c20800001f38401c2087df7c0fbef9df38e10400fbe701f38e11c2080007df384f9c708e10400000f9c200e1040080000007ce10070800040000000070800040000000007ce10470820040000000070800040003ef9c07ce3847082000007ce10070820040000003e708038410020000000038400020000000000001c200010000000000000010000000000000001c200010000000000000010000000001f38401c20801000000001c200010000000000000e1000080000000000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000070800040000000000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4597 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4597 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [3, 9, 20, 37, 38, 39, 40, 44]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [45, 57, 74, 80, 86, 97, 104, 114]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [115, 116, 117, 121, 122, 128, 134, 151]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [157, 163, 164, 168, 169, 170, 171, 172]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [174, 181, 188, 194, 198, 199, 205, 211]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [228, 234, 245, 251, 252, 258, 265, 271]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [272, 273, 274, 275, 276, 282, 288, 294]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [295, 296, 297, 298, 299, 305, 311, 312]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [316, 317, 318, 319, 320, 322, 329, 336]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [342, 359, 376, 382, 388, 389, 393, 394]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [395, 396, 398, 399, 406, 413, 419, 420]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [421, 422, 423, 424, 430, 436, 442, 453]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [465, 466, 470, 471, 472, 473, 477, 478]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [490, 507, 513, 519, 530, 547, 548, 549]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [554, 555, 567, 584, 596, 602, 603, 607]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [614, 627, 631, 632, 638, 644, 661, 667]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [673, 674, 678, 679, 680, 684, 691, 698]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [704, 706, 707, 708, 709, 715]
theorem t17 : g17.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17]
#print axioms ok
end SevenProof.SerialCore258
