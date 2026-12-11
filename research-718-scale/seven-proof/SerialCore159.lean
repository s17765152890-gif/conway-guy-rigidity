import MaskPilot
namespace SevenProof.SerialCore159
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 587, 592, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000010000000001000010000870000000000000000000000000000001000000000000000000080000000008000000004380000000000000000000000000000008000400000000040000400025c000400021c0021c010e7c000000000400000000040000400021c000000020000000012e000000010e0400000873e000000000200000000020001000010e0097000100008700097004bff008702439f0439f01cfbe0001000097000100008700087004b9f00000043810000025ff90000121cf8700000e7df000000004b80040000438021c0025cf92ffc021c090e7c12ffc97fff90e7c3f3efc73ef81f7df0025c012ffc021c010e7c10e7c97fef80004873e5c0004bfffdc0021f9f7e7c0000fbef800000097fe087000873e439f04bff7dfffe439f2fcfbe5fffefffffdcfbf3fdfff7df7c0fbff04bff05fffe439f21cfbf1cfbeffff7c0097e7dfff0087ffffff0439fefffbe00007dff8000002ffff0e7c10e7dff3ef97fffbfffff73effff7df7fffffffffdf7ffdfffffbeffc07fef97fff87ffff73eff9f7ffdf7dffffffc12fffbffff90e7ffffef873efffffdf00003ff7c000043ffffcfbe1cfbfffdf7dffffffffff7dfffffbff7ffff7ffffeffffefffffdffbe07df7dffffe7ffff7dfffeffffefbffffffbe5ffffdffffdcfbfffff7c7df7ffffe700003efbe000073fffff7df1f7ffffef9dffffdffffd3effffffefbffffbfffdf7ffff3ffffdf7df03effdfffffbffffbfffff7ffff7fefffffdf7fffffffffdf7dfffef9c3ef9ffffe100001f7fe00007dfffffbe70fbfffff384ffffefffa41ffffffdf7dfff7cffbe77ffff0ffff4fbff01ffbefffffdfff7dffffffffff7df7fffbe77ffffeffff4fbe7fdf3841f387fffa000000ffdf00003efffbfce107ffffff0807ffdf3f4801f7fffbef9c7ef9c27ce13fffd07fe907fef81f7df7ffdfe7ef9dfffffbfffd3ef9fa7ce13fffdf7fe907ce13e708007083ff48000000fbef80001f3f7cfc2001dfffe90001d3e7090000fbff49f3841f38401c201ffa401d2007df7c0fbe71fbe7e1f384ffff49ffa41f38481c201ffa4f9d2001c200e100001000e9000000007df38000070f9c2400004ffd20000040e10000007ce90070800708000400074800040003ef9c07ce107ce12070807fe900748007080004000748038400004000200000000020000000003e70800001038400000003a400000000200000001c200010000100000000010000000001f38401c2001c200010001d2000100001000000000100008000000000000000000000000000000e100000000080000000008000000000000000000400000000000000000000000000000070800040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4429 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4429 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [3, 9, 10, 11, 12, 13, 14, 15]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [16, 17, 18, 19, 20, 21, 22, 23]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [24, 25, 26, 30, 31, 54, 60, 66]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [67, 68, 74, 97, 103, 104, 108, 128]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [148, 150, 151, 157, 185, 191, 211, 228]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [234, 254, 255, 276, 282, 288, 294, 295]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [296, 297, 298, 299, 305, 316, 339, 359]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [382, 402, 413, 436, 442, 484, 490, 496]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [513, 519, 520, 524, 525, 526, 527, 533]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [539, 540, 561, 562, 563, 564, 566, 567]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [568, 569, 571, 572, 573, 574, 575, 576]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [577, 578, 579, 580, 582, 583, 584, 601]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [602, 603, 604, 605, 606, 607, 608, 609]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [610, 611, 612, 613, 614, 615, 616, 617]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [618, 624, 647, 653, 654, 658, 659, 660]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [661, 667, 690, 691, 695, 696, 697, 698]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [700, 701]
theorem t16 : g16.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16]
#print axioms ok
end SevenProof.SerialCore159
