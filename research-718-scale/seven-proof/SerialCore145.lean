import MaskPilot
namespace SevenProof.SerialCore145
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 570, 592, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000400000000040000400001c0000000000000000000000000000004000000000000000000200000000020000200000e0000000000000000000000000000002000100000000010000100001700010000170000700001f0000000001000000000100001000087000000008000080000b800080000b8100380000f80000000008000000000800048000438005c000400005c0005c0005fc005c0801fc0007c0000f8000400005c000400025c0021c002e7c0200002e0402e0002fe400e0400fe1c03e00007c000200002e001200012e0017e00173e017f001702017f0017f2007fe007f0e01ff0003e00017c001700097f0097000bff00b9f00bfbe038100bf9703f9003ff700f8700ff9f01f0000be000b8004bf805f8005ff805ff805fdf01ff805fcb81ff801ffb807ff807fcf80ffc005f0005fc025fc02fff80ffc02fffc0fef80ffdf03e5c0ffdfc3fdc03fffc07e7c07fef80f8002fe010fe017ffc07fe017ffe07ffc07fef81ffe07fefe1ffe01fffe03ffe03ff7c07fe017f0087fe03ffe03fffc0fff03ffff0ff7c0ffff01f7f0ffffe1fff01fffe03fbe03ff7c0f8043ff01cff01fffe07ff81ffff87ffe07fff80fff87ffff0fff80ffff01fff01ffbe07ff01ff80e7ff03fff03fffc07ffc3ffff87ffc07fff80fff87ffff0fff80ffff03fdf03ff9c07c073ff81f7f81fffe03ffe1ffffc3ffe03fffc07ffc3ffff87ffc07fff81fff81ffce03ff01ffc0fbff01fff01fffe03ffe1ffffc3ffe03fffc0fffc3ffff03ffc0ffff01fe701ff8403e07dff80fbf80ffff01fff0ffffe1fdf01fffe07dfe1ffff81ffe07fff80fff80ffc201fd00ffc07dff80fff80ffff00fff0feffc0fff03effc07ffc0fffd00ffc07ffd00fe100fe8003e03effc07cfc07fff8077f87f7fe074f81f7fe03efe07ffe807fe03ffe807f4807f4001f4007fe03e7fc03ffc03bff003ff03a7f403ff01f7f403ff403ff4003f403fa4003a000fa0001f01f3fe01c3e01dff8013f81d3fa010380fbfa01f3a01ffa001d201fd2001d0007d0000f8001ff00e1fc00ffc009fd001fd0081d001fd00f9d000fd000e900009000e8000080007c0000f8070fe0040e004fe8000e8040e80000807ce80070800748000400074000040003e00007c0007f002074007f4000740007400004000740038400024000200000000020000000003e0000380103a000020003a000020000200000001c200010000100000000010000000001f00001c0001d000010001d0000100001000000000100008000000000000000000000000000000e000008000080000000008000000000000000000400000000000000000000000000000070000040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4412 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4412 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [3, 4, 5, 6, 7, 8, 9, 13]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [14, 26, 27, 28, 29, 30, 31, 37]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [46, 47, 48, 49, 50, 51, 68, 69]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [70, 71, 72, 73, 74, 88, 89, 90]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [91, 111, 112, 113, 114, 128, 129, 130]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [131, 132, 133, 134, 151, 152, 153, 154]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [155, 156, 157, 171, 172, 173, 174, 194]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [195, 196, 197, 211, 212, 213, 214, 215]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [216, 217, 234, 235, 236, 237, 238, 239]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [254, 255, 256, 257, 258, 259, 271, 272]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [276, 277, 278, 279, 280, 281, 282, 293]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [294, 295, 296, 297, 298, 299, 311, 312]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [313, 314, 315, 316, 322, 333, 334, 335]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [336, 337, 338, 339, 353, 354, 355, 356]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [357, 358, 359, 376, 377, 378, 379, 380]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [381, 382, 396, 397, 398, 399, 419, 420]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [421, 422, 436, 437, 438, 439, 440, 441]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [442, 459, 460, 461, 462, 463, 464, 479]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [480, 481, 482, 501, 502, 503, 504, 505]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [506, 519, 520, 521, 522, 523, 524, 541]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [542, 543, 544, 545, 546, 547, 556, 557]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [561, 562, 563, 564, 565, 566, 567, 578]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [579, 580, 583, 584, 585, 586, 588, 589]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [596, 597, 598, 599, 600, 601, 607, 618]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [619, 620, 621, 622, 623, 624, 630, 638]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [639, 640, 641, 642, 643, 644, 661, 662]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [663, 664, 665, 666, 667, 681, 682, 683]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [684, 704, 705, 706, 707, 715]
theorem t27 : g27.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27]
#print axioms ok
end SevenProof.SerialCore145
