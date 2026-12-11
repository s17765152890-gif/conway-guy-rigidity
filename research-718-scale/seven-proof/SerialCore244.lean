import MaskPilot
namespace SevenProof.SerialCore244
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 550, 590, 592, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000400000000040000000005c00000000000000000000000000000040000000000000000000000000000000000004000000000000000000200000000020000000012e000000010000000001700000000170200000017f00000000010000000001000000000170000000000000001000000000100001000097000000008000000000b800000004b810000005ff80000005c080000005fc80000005fcb8000001ff8000000005c000000005c080004005fc000040000400005c000400025c0005c002ffc0000002e040000012fe40000017fe5c000017ffc0000017f2e0000017fee0400007fffe000001ffc200000017f200010017f2e0017007fe000170001700097f0017000bff0017f00bffe000000bf97000005fff7000005fffff00005fffe100001ffbf900001ffff9700007ffff000000ffcb8004005ffb8005c01ffff805fc07ff0005fc005fc02fff805fc02fffc01ff82ffff000000ffdfc00017ffffc00007fffff80007fffe5c0001ffffdc0001ffffffc0003ffff8000007fefe017007fffe017f01ffffc17fe03ff0007fe017fe0bfffc07fe03ffff01ffc3ffff000000ffffe0001ffffff00007fffffc0007ffff7f0000ffffff0000ffffffe0001ffff8000007ffff05fc07ffff01ff80ffffe1fff01ff8007ff01fff0ffffc07ff03ffff80ffc3ffff8000007ffff0001ffffffc0003fffffc0003ffffff80007fffff80007ffffff0001ffffc000003ffff87fe03ffff81ffc07fffe1fff01ffc003ff01fff0ffffe03ff01ffffc07f41ffffc000003ffff0000ffffffe0001fffffe0001fdffffc0007fffffc0001ffffff0000ffffe000001ffff87ff01ffff80ffc07fffa0ffd00ffc001ff80ffd07ffff01fd00ffffc01d00feffc000003ffff80007ffffff000077ffff000074ffffc0003fffffc00007ffffd00007f7fe000001fffe83ff007ffe807f403ffe807f4007f4001ffc07f403ffff0074003bff4004003a7fe000001ffffc0001d3ffff000013fbff000010ffff40001fffff400001dfff400001d3fa000000fffa01fd001ffa001d001fd2001d0001d0000ffc01d000e9fd00100009fd000000087ff000000ffffc000040effd000000e9fd0000007ffd0000074ffd0000004fe900000040e80000007fe80074000748000400074000040000400007f400400020740000000074000000003ff0000003a7f400000027f400000020740000003ff400000103a400000003a000000000200000001d200010000100000000010000000000000001d000000000100000000010000000001fd000000081d000000001d000000000100000000e9000000000800000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000074000000000400000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4580 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4580 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [14, 15, 16, 17, 18, 19, 20, 21]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [22, 23, 24, 25, 26, 27, 28, 29]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [54, 55, 56, 57, 58, 59, 60, 61]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [62, 63, 64, 65, 66, 67, 68, 69]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [97, 98, 99, 100, 101, 102, 103, 104]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [105, 106, 107, 108, 109, 110, 111, 131]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [132, 133, 134, 135, 136, 137, 138, 139]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [140, 141, 142, 143, 144, 145, 146, 147]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [148, 149, 150, 151, 152, 153, 154, 174]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [175, 176, 177, 188, 189, 190, 191, 192]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [193, 194, 214, 215, 216, 217, 218, 219]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [231, 232, 233, 234, 235, 236, 237, 256]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [257, 258, 259, 273, 274, 275, 276, 277]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [278, 279, 291, 292, 293, 294, 295, 296]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [297, 298, 299, 300, 301, 302, 313, 314]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [315, 316, 317, 318, 319, 333, 334, 335]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [336, 356, 357, 358, 359, 360, 361, 362]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [373, 374, 375, 376, 377, 378, 379, 399]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [400, 401, 402, 403, 404, 405, 413, 415]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [416, 417, 418, 419, 439, 440, 441, 442]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [443, 444, 445, 446, 447, 448, 449, 450]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [451, 452, 453, 454, 455, 456, 457, 458]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [459, 460, 461, 462, 481, 482, 483, 484]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [485, 486, 487, 488, 489, 490, 491, 492]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [493, 494, 495, 496, 524, 525, 526, 527]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [528, 529, 530, 531, 532, 533, 534, 535]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [536, 537, 538, 539, 564, 565, 566, 567]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [568, 569, 571, 572, 573, 574, 575, 576]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [577, 578, 579, 607, 608, 609, 610, 611]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [612, 613, 614, 615, 616, 617, 618, 619]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [620, 621, 647, 648, 649, 650, 651, 652]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [653, 654, 655, 656, 657, 658, 659, 660]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [661, 662, 663, 689, 690, 691, 692, 693]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [694, 695, 696, 697, 698, 699, 700, 701]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [702, 703, 704]
theorem t34 : g34.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34]
#print axioms ok
end SevenProof.SerialCore244
