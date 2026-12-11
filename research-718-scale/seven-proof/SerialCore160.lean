import MaskPilot
namespace SevenProof.SerialCore160
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 590, 592, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000400000000040000400005c0000000000000000000000000000004000000000000000000200000000020000000002e0000000000000000000000000000002000100000000010000100001700010000170001700017f0000000001000000000100001000097000000008000000000b800000000b810000000bf800000000080000000008000400004b8005c000400005c0005c0005fc005c0805fc005fc001ff8000400005c000400025c0005c002ffc0000002e040000002fe40000402fe5c000000ffc000000002e001000012e001700017fe017f001702017f0017f2017fe017f2e07ff007fe001ffc001700097f0017000bff0017f00bffe000100bf97000100bff70001703ffff000000ffe00000004bf805c0005ff805fc005fff05ff805fcb81ff805ffb81fff01ffff87ffc07ff000ffc005fc02fff805fc02fffc01ff82ffff0005c0ffdfc005c0ffffc005fc3ffff8000007fe00000017ffc17f0017ffe07fe017fff87ffc07fefe1ffc07fffe1fff01ffffc3ffe03ff0007fe017fe0bfffc07ff03ffff01ffc3ffff0017f0ffffe017f0ffffe007fe1ffffc000003ff0000005fffe1ff801ffff87ff01ffff87ffc07ffff0ffc07ffff0fff80ffffe1fff01ff8007ff01fff0ffffc07ffc3ffff80ffc3ffff805ff87ffff01ff87ffff007ff0ffffc000003ff8000007fffe1ffc01ffffc3ff01ffffc3ff403ffff87fe03ffff87ffc07fffe1fff01ffc003ff01fff0ffffe03ffe1ffffc07fe1ffffc07ffc3ffff01ffc3ffff003ff0ffff4000001ff8000007ffff0ffc00ffffe1fd00ffffe1fd001ffff87ff01ffff81ffc07fffa0ffd00ffc001ff80fff87ffff01fff0ffffc07ff0feffc07ffc3fffd00ffc0fffd001fd07ffd0000000ffc000003ffff87f4007fffe074007f7fe074001fffe83ff007ffe807f403ffe807f4007fe001ffc07ffc3ffff01fff03bff403ff03a7f403ff41fff4007f403ff40007403fa40000000ffe000001ffff81d0001dffa010001d3fa010000fffa01fd001ffa001d001fd2001d0007ff000ffc01ffc0e9fd00ffd009fd001fd0081d001fd00ffd0001d000e900001000e8000000007fe00000074fe80400004fe800000040e80000007fe80074000748000400074000040003ff0007f4007f402074007f400074000740000400074003a400004000200000000020000000003fa000000103a000000003a000000000200000001d200010000100000000010000000001fd0001d0001d000010001d0000100001000000000100008000000000000000000000000000000e800000000080000000008000000000000000000400000000000000000000000000000074000040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4432 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4432 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [6, 7, 8, 9, 10, 11, 12, 13]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [14, 15, 16, 17, 18, 19, 20, 21]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [22, 23, 24, 25, 26, 27, 28, 29]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [48, 49, 50, 51, 63, 64, 65, 66]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [67, 68, 69, 70, 71, 91, 92, 93]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [94, 105, 106, 107, 108, 109, 110, 111]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [131, 132, 133, 134, 145, 147, 148, 149]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [150, 151, 152, 153, 154, 174, 175, 176]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [177, 188, 189, 190, 191, 192, 193, 194]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [214, 215, 216, 217, 231, 232, 233, 234]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [235, 236, 237, 256, 257, 258, 259, 273]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [274, 275, 276, 277, 278, 279, 291, 292]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [293, 294, 295, 296, 297, 298, 299, 300]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [301, 302, 313, 314, 315, 316, 317, 318]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [319, 333, 334, 335, 336, 356, 357, 358]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [359, 360, 361, 362, 376, 377, 378, 379]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [399, 400, 401, 402, 403, 404, 405, 416]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [417, 418, 419, 439, 440, 441, 442, 443]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [444, 445, 459, 460, 461, 462, 481, 482]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [483, 484, 485, 486, 487, 499, 500, 501]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [502, 521, 522, 523, 524, 525, 526, 527]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [528, 529, 530, 541, 542, 543, 544, 561]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [563, 564, 565, 566, 567, 568, 569, 571]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [572, 573, 574, 575, 576, 577, 578, 579]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [580, 582, 583, 584, 585, 586, 598, 599]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [600, 601, 602, 603, 604, 605, 606, 607]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [608, 609, 610, 611, 612, 613, 614, 615]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [616, 617, 618, 619, 620, 621, 641, 642]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [643, 644, 655, 656, 657, 658, 659, 660]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [661, 662, 663, 664, 684, 685, 686, 687]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [695, 697, 698, 699, 700, 701, 702, 703]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [704]
theorem t31 : g31.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31]
#print axioms ok
end SevenProof.SerialCore160
