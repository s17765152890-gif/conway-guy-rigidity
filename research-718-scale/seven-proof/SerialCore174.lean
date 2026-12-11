import MaskPilot
namespace SevenProof.SerialCore174
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 570, 587, 592, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000010000000000000010000870000000000000000000000000000001000000000000000000080000000000000080004380000000000000000000000000000008000400000000000000400021c00000000400021c010e7c000000000400000000000000400021c000000000000200010e00000000200410e00873e000000000200000000000000200010e008700000000100008700439f00100208710439f01cfbe000100008700000000100008700439f00000008010438021cf8000010438871cf80e7df00008000438000000008000438021cf90e7c00400821c010e7c073ef821c438e7dc73ef81f7df0021c010e7c00400021c410e7c873ef8000410e21c73e039f7c00021c73ee7df7c0fbef8010e00873e00000010e20873e439f7dcfbe08710e39f01cfbe07df7e39f73efbff7df7c0fbf70439f01cfbe08710439f71cfbee7df7c00871cfb9f7df03efbf00439f7dffbefbe07dfb821cf80e7df0000821cfb8e7df73efbff7df8e7dcfbef81f7df83efdfbeffdf7fffbefdc17efd073ef81f7df0e7dc73effdf7dffbefdc10e7df7fefbefc1f7efc873efbfffdf7ce0bf7e839f7c0fbef8010e39f7fefbeffdf7eefbf7efbff7df7c0fbf7e5fbf7dfffeffff7dfbf41dfbe07df7c0fbf7cfbff7dfffefbf77dfbf41cfbeffff7dfbf2fdfbee7df7fffbef9c20efdf03efbe07dfb821cfbeffff7df3befdfa7efdf7fffbef9c17efdf77efbfffdf7fef9f7ef81f7df03efdc17efdf7fffbfffdf7efd3f7ef81f7df7fefbf7efbbf7dffbefbff7ce38400fbef81f7ce0bf7e839f7dfffefbe709fbf7c1fbefbff7df3841dfbeffdf7dffbe71df387df7c0fbe705fbf41dfbeffff7dffbefdfbe0fdf7c0fbef9df38fdf7fefbe77df38ef9c2080007df380f9c20efdf03efbeffdf7ce1007efbe07df7cef9c70801f7df3bef9c77ce1047083ef9c07ce1077ef81f7df7fefbe77ce3f7df03ef9c07ce3847083ef9df7ce13e70823840000003e708038400fbef81f7df3be71c20001f7ce03e71c238410000fbe709f38411c20001001f38401c2007df7c0fbe71df38e11c20fbe701f38401c20801001f384f9c200e10000800000000e1000080007df380f9c708e10400000f9c200e1040080000007ce10070800040000000070800040003ef9c07ce1047082004007ce100708000400000000708038400020000000000000020000000003e708038410020000000038400020000000000001c200010000000000000010000000001f38401c20001000000001c2000100000000000000100008000000000000000000000000000000e100008000000000000008000000000000000000400000000000000000000000000000070800040000000000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4449 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4449 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [3, 9, 10, 11, 12, 13, 14, 20]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [27, 31, 32, 33, 34, 35, 37, 38]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [39, 40, 44, 45, 51, 57, 74, 80]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [86, 87, 91, 97, 104, 111, 113, 114]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [121, 128, 134, 151, 157, 163, 164, 168]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [169, 170, 171, 172, 174, 181, 188, 194]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [198, 205, 211, 228, 234, 245, 251, 252]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [258, 265, 271, 272, 273, 274, 275, 276]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [282, 288, 294, 295, 296, 297, 298, 299]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [305, 312, 316, 317, 318, 319, 320, 322]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [329, 336, 342, 359, 376, 382, 389, 396]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [398, 399, 406, 413, 419, 420, 421, 422]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [423, 424, 430, 436, 442, 453, 459, 466]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [473, 479, 483, 490, 496, 507, 513, 519]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [530, 536, 537, 541, 542, 543, 547, 548]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [549, 552, 553, 554, 555, 556, 557, 558]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [559, 560, 561, 567, 573, 579, 580, 582]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [583, 584, 596, 597, 601, 602, 603, 604]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [605, 607, 614, 621, 623, 624, 625, 626]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [627, 631, 632, 638, 644, 661, 667, 673]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [674, 678, 679, 680, 681, 683, 684, 691]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [698, 704, 705, 706, 707, 708, 715]
theorem t21 : g21.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21]
#print axioms ok
end SevenProof.SerialCore174
