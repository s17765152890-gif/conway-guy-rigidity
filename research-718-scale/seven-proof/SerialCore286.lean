import MaskPilot
namespace SevenProof.SerialCore286
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 550, 587, 590, 592, 593, 594]
def d : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000010000000009700000000000000000000000000000010000000000000000000000000000000000001000000000000000000000000000008000000004b80000000000000000040000000025c08000012ffc000000000000000000040000000025c000000000000000000000000040000400025c0000000000000000020000000012e040000097fe00000000000000009702000004bff2e00005fffe0000000010000000009702000004bff0000000000000010000100009700097004bff00000000000000004b810000025ff9700002ffff0000000008000012ffcb810017fffff80017ffff000000025c08000012ffcb800017fff800000000400025c0025c012ffc12ffc17fff80000000040000097fe5c0000bfffffc000bffff800000012e04005fffffe5c05ffffffc001fffff2000004bff2e00005fffffe0005ffffc000000097004bff04bff05fffe5fffe5ffffc00000009700002ffffff0002ffffffe000fffff90000025ff97017ffffffff07ffffffe001ffffdb800017fffff80017ffffff0007ffffc0000012ffc17fff97fff97ffff7ffff7ffffc0000012ffc000bffffff8003fffffff000ffffedc0000bfffffc1fffffffff87ffffffe000ffff7fe0005ffffffc001fffffff8007ffff4000005fffe5ffffdffffdffffffffff7ffff4000005fffe000fffffffc003fffffff0007fffbff0002ffffffe1fffffffffc3ffffffa0007feffff0007ffffffe001fffffff8003fffd0000017ffff7fffffffffdffffdffffd3fffd0000017ffff000fffffffc001ffffffd0003ff7fff8003fffffff0fffffffffc1fffffe80001dbffff8007ffffffe000ffffffe8001ffa4000001fffff7ffff7ffff4ffff4ffff41ffa4000001fffff0007ffffff4000ffffff40000edffffc003fffffff07ffffffff4074ffd2000004fffff8003ffffffa0007fffffa00007480000001ffffd3fffd3fffd07fe907fe9007480000001ffffd0003fffffd00003a7fe90000027ffffc001ffffffd01d3fffffd00103a40000000ffffe8001fffffe80001d3ff4800001000000000ffff41ffa41ffa401d2001d20001000000000ffff40000e9ffa40000081d200000007ffff4000ffffff40040e9ffa4000008000000007fffa000074ffd20000040e900000000000000007fe90074800748000400004000000000000007fe90000020748000000004000000003fffd00003a7fe900000207480000000000000003ff480000103a4000000002000000000000000001d200010000100000000000000000000000001d200000000100000000000000000001ffa40000081d2000000001000000000000000000e9000000000800000000000000000000000000004000000000000000000000000000000000000400000000000000000000000000000074800000000400000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4657 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4657 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [20, 21, 22, 23, 51, 53, 54, 55]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [56, 57, 58, 59, 60, 61, 62, 63]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [64, 65, 66, 77, 94, 95, 96, 97]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [98, 99, 100, 101, 102, 103, 104, 105]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [106, 137, 138, 139, 140, 141, 142, 143]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [144, 145, 146, 147, 148, 179, 180, 181]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [182, 183, 184, 185, 186, 187, 188, 189]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [190, 191, 208, 210, 211, 212, 213, 214]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [215, 216, 217, 218, 219, 220, 221, 222]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [223, 224, 225, 226, 227, 228, 229, 230]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [231, 232, 234, 254, 296, 316, 336, 338]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [339, 356, 358, 359, 360, 361, 362, 363]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [364, 365, 366, 367, 368, 369, 370, 371]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [372, 373, 374, 375, 376, 377, 378, 379]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [380, 382, 402, 403, 404, 405, 406, 407]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [408, 409, 410, 411, 412, 413, 444, 445]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [446, 447, 448, 449, 450, 451, 452, 453]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [454, 455, 456, 484, 486, 487, 488, 489]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [490, 491, 492, 493, 494, 495, 496, 497]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [498, 499, 527, 528, 529, 530, 531, 532]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [533, 534, 535, 536, 537, 538, 539, 571]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [572, 573, 612, 613, 614, 615, 616, 641]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [643, 644, 645, 646, 647, 648, 649, 650]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [651, 652, 653, 654, 655, 656, 657, 658]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [659, 660, 664, 667, 687, 688, 689, 690]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [691, 692, 693, 694, 695, 696, 697, 698]
theorem t25 : g25.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25]
#print axioms ok
end SevenProof.SerialCore286
