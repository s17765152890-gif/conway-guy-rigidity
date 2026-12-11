import MaskPilot
namespace SevenProof.SerialCore229
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 550, 570, 592, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000400000000040000400001c00000000000000000000000000000040000000000000000000000000000000000004000000000000000000200000000020000200010e000000010000100001700010000170200700001f00000000010000000001000010000070000000000000001000000000100001000087000000008000080000b800080004b810438005cf80400005c0805c0005fc801c0801fc3807c0000f8000400005c000400005c0801c40007c000040000400005c000400025c0021c002e7c0200002e0402e0012fe410e0417fe1d73e017f7c0702017f2e07f2007fee05f0e01ff3e03e00017c201700017f200712007f0e01f70003e000170001700097f0097000bff00b9f00bfbe038100bf9743f905fff71cf875fff9ffdf01ffbe17cb81ffbf97fb817fff87fcf80ffdf01f0805fcb81fc801ffb807df807fcf80ffc005f0005fc025fc02fff80ffc02fffc0fef80ffdf03e5d0ffdff3fdc7ffffdf7e7ffffeffef85fffe5fefe5ffffdfffe1ffffe7ff7c07fef81f2e07fefe1ffe01fffe03ffe03ff7c07fe017f0087fe03ffe03fffc0fff03ffff0ff7c0ffff01f7fcfffffdfff7ffffffbfbfffff7fff97ffff7ffff7fffffffdf9fffffbffbe07fff80fbf87ffff0fff80ffff01fff01ffbe07ff01ff80e7ff03fff03fffc07ffc3ffff87ffc07fff80ffff7ffffefeffffffffffdffffffff7dffffffff7fffffffffefefffffdfffe03fffc07ffc3ffff87ffc07fff81fff81ffce03ff01ffc0fbff01fff01fffe03ffe1ffffc3fbe03fffc0fbffbfffff3f7fffffffdffffdffffd3fffdfffffbfbffffffdfff7ffffe7fdf01fffe07dfe1ffff81ffe07fff80fff80ffc201fd00ffc07dff80fff80ffff00fff0feffc0e9f03effc07dffcfffff0ffff7ffff4feff4ffff43effefffffcfdf7ffffc77f9ff7fe174f81f7fe03efe07ffe807fe03ffe807f4807f4001f4007fe03e7fc03f7c03bff0027f03a7f4021f01f7fe03e7fc3fffd03bfd3fbff03a7d0fbff01f7ff3fff5c3e71dfff413f85d3fa010380fbfa01f3a01ffa001d201fd2001d0001d0000f8001df00e1fc0091c009fd0001d0087d0000f80f9ff00e1f40effc009fc0e9fd0081c07dfd00f9d70ffd040e104fe9000e8040e80000807ce80070800748000400074000040000400007c000470020740000400074000040003e00007c0387f002070027f400074020740000403e7400384103a400020003a000020000200000001c200010000100000000010000000000000001c000010000100000000010000000001f00001c0081d000010001d000010000100000000e1000080000800000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000070000040000400000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4560 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4560 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [3, 37, 80, 88, 111, 128, 129, 130]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [131, 132, 133, 134, 151, 152, 153, 154]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [155, 156, 157, 171, 172, 173, 174, 194]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [195, 196, 197, 211, 212, 213, 214, 215]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [216, 217, 234, 235, 236, 237, 238, 239]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [254, 255, 256, 257, 258, 259, 271, 272]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [276, 277, 278, 279, 280, 281, 282, 293]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [294, 295, 296, 297, 298, 299, 311, 312]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [313, 314, 315, 316, 322, 333, 334, 335]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [336, 337, 338, 339, 353, 354, 355, 356]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [357, 358, 359, 376, 377, 378, 379, 380]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [381, 382, 396, 397, 398, 399, 419, 420]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [421, 422, 430, 436, 437, 438, 439, 440]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [441, 442, 459, 460, 461, 462, 463, 464]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [470, 482, 505, 506, 513, 547, 567, 589]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [607, 630, 638, 667, 681, 704, 705, 715]
theorem t15 : g15.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15]
#print axioms ok
end SevenProof.SerialCore229
