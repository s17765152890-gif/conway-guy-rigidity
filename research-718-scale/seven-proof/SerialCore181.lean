import MaskPilot
namespace SevenProof.SerialCore181
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 587, 590, 592, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000010000000000000010000970000000000000000000000000000001000000000000000000080000000000000000004b80000000000000000000000000000008000400000000000000400025c00000000000025c012ffc000000000400000000000000400025c000000000000000012e0000000000040000097fe000000000200000000000000000012e0097000000000000097004bff000002000104bff05fffe0001000097000000000000097004bff00000000010000025ff80000100009700002ffff000000004b8000000000000000025ff92ffc000008000012ffc17fff80004b8025d7fff97ffff0025c012ffc000000000412ffc97fff8000400025c0000bfffc00025c012ffc000bffff800000097fe0000000002000004bfffdfffe00012e00005fffe5ffffc0097fe4bffffffdfffff04bff05fffe00010000975fffefffffc0097004bff0002ffffe004bff25fffe000fffff8000002ffff000000004b800017fffffffff0025ff80017ffff7ffffc12ffff7fffffffdffffd17fff97ffff0025c012ffffffffffffc12ffc17fff8003ffffe017fffbfffff000ffffe800000bffff800000097fe0005ffffffffff00bfffc001fffff7ffff45fffffffffffff4ffff45ffffdfffff04bff05fffffffffffff45fffe5ffffc003ffffa05ffffffffff0007fffa000000fffff8000002ffff0007fffffffffd02ffffe001ffffd3fffd17ffffffffffffd07fe907ffffdffffd17fff97ffffffffffffd17ffff7ffffc001fffe807fffffffffd0003ff48000000ffffe800000bffff8007ffffeffff403ffffe000ffff41ffa41ffffffffffffa401d2007ffff4ffff45ffffdffffffff7fffa41fffff7ffff4000ffd2007fffffffff40000e9000000007fffa000000fffff8003fffd27fe9003ffffa0007fe90074801fffffbfffd74800040003fffd07fe907ffffdffffffe93ff4801ffffd3fffd00003a40003fffdfffe90000020000000003ff48000000ffffe8001ffa401d20001fffe80001d200010000ffff49ffa410000000001ffa401d2007ffff4ffff5d200e90000ffff41ffa400000800001ffa4ffd200000000000000000e9000000007fffa0000748000400000ffd20000040000000007fe90074800000000000074800040003fffd07fe9040002000007fe90074800000000000074803a400000000000000000020000000003ff4800001000000000003a400000000000000001d200010000000000000010000000001ffa401d20000000000001d2000100000000000000100008000000000000000000000000000000e900000000000000000008000000000000000000400000000000000000000000000000074800040000000000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4469 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4469 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [11, 12, 13, 14, 15, 16, 17, 18]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [19, 20, 21, 22, 23, 24, 25, 26]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [27, 28, 29, 30, 31, 32, 33, 34]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [35, 37, 54, 55, 56, 57, 58, 59]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [60, 61, 62, 63, 64, 65, 66, 108]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [110, 111, 112, 113, 114, 115, 117, 137]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [138, 139, 140, 141, 142, 143, 144, 145]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [146, 147, 148, 168, 170, 171, 188, 190]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [191, 192, 194, 248, 250, 251, 252, 253]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [254, 265, 267, 268, 270, 271, 272, 273]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [274, 296, 316, 318, 319, 320, 322, 339]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [340, 342, 396, 398, 399, 400, 402, 422]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [444, 445, 446, 447, 448, 449, 450, 451]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [452, 453, 454, 455, 456, 473, 475, 476]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [477, 478, 479, 480, 481, 482, 524, 526]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [527, 528, 529, 530, 531, 532, 533, 534]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [535, 536, 537, 538, 539, 552, 553, 555]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [556, 557, 558, 559, 560, 561, 562, 563]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [564, 565, 566, 567, 568, 569, 571, 572]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [573, 574, 575, 576, 577, 578, 579, 580]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [601, 603, 604, 605, 606, 607, 608, 609]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [610, 611, 612, 613, 614, 615, 616, 617]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [618, 619, 620, 621, 622, 623, 624, 625]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [627, 647, 648, 649, 650, 651, 652, 653]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [654, 655, 656, 657, 658, 681, 698, 700]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [701, 702, 703, 704, 705, 706, 707]
theorem t25 : g25.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25]
#print axioms ok
end SevenProof.SerialCore181
