import MaskPilot
namespace SevenProof.SerialCore265
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 587, 590, 592, 593, 594]
def d : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000100000000000000000009700000000000000000000000000000010000000000000000000000000000000000001000000000000000000080000000000000000004b8000000000000000025c000000000008000012ffc000000000400000000000000000025c000000000000000400000000000000400025c000000000000000012e0000000000040000097fe0000000002000004bff00000000012e00005fffe0000000097000000000002000104bff0000000001000097000000000000097004bff00000000010000025ff80000000009700012ffff000000004b800017fff8010000025ff80017ffff08000012ffc0000000004b8025d7fff8000000025c012ffc000000000412ffc97fff8000000025c0000bfffc000000012ffc005fffff840000097fe0005ffffc25c0004bfffc001fffff2e00005fffe0000000097fe4bffffffc0000004bff05fffe00000000975fffefffffc0000004bff0002ffffe10000025fffe017fffff9700002ffff0007ffffcbff0017ffffe001ffffdff80017ffff00000012ffff7fffffffc0000017fff97ffff00000012ffffffffffffc0000017fff8003ffffe5c0000bfffff01fffffeffc000bffff8007ffff7fff805fffffe000fffffffc001fffff0000005fffffffffffff4000005ffffdfffff0000005fffffffffffff4000005ffffc003ffffbff0002ffffff01ffffffffe000fffff8003ffffffffc07fffffa0007feffffe001ffffd0000017ffffffffffffd0000007ffffdffffd0000017ffffffffffffd0000007ffffc001fffffff8003fffffd00ffff7ffff000ffffe8001ffbfffffc07ffffe80001d3ffffe000ffff4000001ffffffffffffa40000007ffff4ffff4000001ffffffff7fffa40000007ffff4000ffdffffc003fffff4007fe9fffff0007fffa000074ffffff403fffd20000043ffffa0007fe90000001fffffbfffd74800000003fffd07fe90000001ffffffe93ff4800000003fffd00003a7ffffc001fffe90001d21ffffd0003ff48000010fffffd001ffa400000001fffe80001d200000000ffff49ffa410000000001ffa401d200000000ffff5d200e90000000001ffa40000087ffff4000ffd200000400ffff40000e9000000007fffa4000748000000000ffd20000040000000007fe90074800000000000074800040000000007fe90400020000000000074800000003fffd00003a40000000007fe90000020000000003ff4800001000000000003a400000000000000001d200010000000000000010000000000000001d200000000000000000010000000001ffa400000800000000001d200000000000000000e9000000000000000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000074800000000000000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4617 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4617 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [11, 12, 13, 14, 15, 16, 17, 18]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [19, 20, 21, 22, 23, 60, 61, 62]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [63, 64, 65, 66, 91, 93, 94, 95]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [96, 97, 98, 99, 100, 101, 102, 103]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [104, 105, 106, 117, 137, 138, 139, 140]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [141, 142, 143, 144, 145, 146, 147, 148]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [168, 170, 171, 172, 173, 174, 175, 176]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [177, 178, 179, 180, 181, 182, 183, 184]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [185, 186, 187, 188, 189, 190, 191, 192]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [194, 248, 250, 251, 252, 253, 254, 255]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [256, 257, 258, 259, 260, 261, 262, 263]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [264, 265, 266, 267, 268, 269, 270, 271]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [272, 273, 274, 296, 316, 318, 319, 320]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [321, 322, 323, 324, 325, 326, 327, 328]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [329, 330, 331, 332, 333, 334, 335, 336]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [337, 338, 339, 340, 342, 396, 398, 399]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [400, 401, 402, 403, 404, 405, 406, 407]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [408, 409, 410, 411, 412, 413, 414, 415]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [416, 417, 418, 419, 420, 421, 422, 444]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [445, 446, 447, 448, 449, 450, 451, 452]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [453, 454, 455, 456, 487, 488, 489, 490]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [491, 492, 493, 494, 495, 496, 497, 498]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [499, 524, 526, 527, 528, 529, 530, 531]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [532, 533, 571, 572, 573, 574, 575, 576]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [577, 578, 579, 580, 601, 603, 604, 605]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [606, 607, 608, 609, 610, 611, 612, 613]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [614, 615, 616, 627, 652, 653, 654, 655]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [656, 657, 658, 681, 683, 684, 685, 686]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [687, 688, 689, 690, 691, 692, 693, 694]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [695, 696, 697, 698, 699, 700, 704, 706]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [707]
theorem t30 : g30.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30]
#print axioms ok
end SevenProof.SerialCore265
