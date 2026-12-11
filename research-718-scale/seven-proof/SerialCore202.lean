import MaskPilot
namespace SevenProof.SerialCore202
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 550, 587, 590, 592, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000001000010000970000000000000000000000000000001000000000000000000000000000008000000004b800000000000000000000000000000080000000000000000000000040000400025c0025c012ffc000000000000000000040000400025c0000000000000000020000000012e040000097fe000000000000000000020000000012e00000000000000000100009700097024bff04bff05fffe0000000010000100009700097004bff00000000000000004b810000125ff9700002ffff0000000008000000004b800000025ff800000000000000025c092ffc12ffcbffff97fff97ffff000400025c0025c012ffc12ffc17fff80000000040000497fe5c0025ffffffc000bffff800000012e000000097fe000000bfffc000000002000004bff2ffffe5fffffffffdffffdfffff0097004bff04bff05fffe5fffe5ffffc00100009700097ffffff04bfffffffe000fffff80000025ff8000002ffff000002ffffe00000004b800017fffffffff7ffffffffffffffdffffd12ffc17fff97fff97ffff7ffff7ffffc025c012ffc12ffffffff97fffffffff000ffffe800000bfffc00000bffff800003ffffe00000097fe0005ffffffffffffffffffff7ffff4ffff45fffe5ffffdffffdffffffffff7ffff44bff05fffe5fffffffffdffffffffff0007fffa000002ffffe00000fffff800003ffffa000002ffff0007fffffffffdfffffffffd3fffd07fe917ffff7fffffffffdffffdffffd3fffd17fff97ffff7fffffffffffffffffffd0003ff48000003ffffe00000ffffe800001fffe800000bffff8007fffffffff4ffffffffa41ffa401d201fffff7ffff7ffff4ffff4ffff41ffa45ffffdfffffffffffffff7fffffffff40000e900000003ffffa000007fffa000000ffd2000000fffff8003fffffffe907ffffff48007480004001ffffd3fffd3fffd07fe907fe90074807ffffdffffdfffffffffd3ffffa7fe9000002000000001fffe8000003ff480000003a40000000ffffe8001ffffffd2001d3ff4900001000000000ffff41ffa41ffa401d2001d200010007ffff4ffff4ffffe9ffa41ffa481d20000000000000000ffd20000000e90000000008000000007fffa000074ffd24000040e900000000000000007fe90074800748000400004000000003fffd07fe907fe920748007480004000000000000000003a400000000200000000000000000003ff480000103a4000000002000000000000000001d200010000100000000000000000001ffa401d2001d20001000010000000000000000000000008000000000000000000000000000000e900000000080000000000000000000000000000400000000000000000000000000000074800040000400000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4509 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4509 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [11, 12, 13, 14, 15, 16, 17, 18]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [19, 20, 21, 22, 23, 24, 25, 26]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [27, 28, 29, 30, 31, 51, 53, 54]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [55, 56, 57, 58, 59, 60, 61, 62]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [63, 64, 65, 66, 67, 68, 69, 70]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [71, 72, 73, 74, 75, 77, 94, 95]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [96, 97, 98, 99, 100, 101, 102, 103]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [104, 105, 106, 148, 188, 190, 191, 208]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [210, 211, 212, 213, 214, 225, 227, 228]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [230, 231, 232, 234, 254, 296, 316, 336]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [338, 339, 356, 358, 359, 360, 362, 379]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [380, 382, 402, 484, 486, 487, 488, 489]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [490, 491, 492, 493, 494, 495, 496, 497]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [498, 499, 512, 513, 515, 516, 517, 518]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [519, 520, 521, 522, 523, 524, 525, 526]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [527, 528, 529, 530, 531, 532, 533, 534]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [535, 536, 537, 538, 539, 561, 562, 563]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [564, 565, 566, 567, 568, 569, 571, 572]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [573, 574, 575, 576, 577, 578, 579, 580]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [601, 603, 604, 605, 606, 607, 608, 609]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [610, 611, 612, 613, 614, 615, 616, 617]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [618, 619, 620, 621, 622, 623, 624, 641]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [643, 644, 645, 646, 647, 648, 649, 650]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [651, 652, 653, 654, 655, 656, 657, 658]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [659, 660, 661, 662, 663, 664, 665, 667]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [687, 688, 689, 690, 691, 692, 693, 694]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [695, 696, 697, 698]
theorem t26 : g26.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26]
#print axioms ok
end SevenProof.SerialCore202
