import MaskPilot
namespace SevenProof.SerialCore303
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 550, 570, 581, 592, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000040000400801c000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000100000000010000100201700010020170200700e01f0000000001000000000100001002007000000000000000000000000000000100000000000000000000000000000000040000400805c000400805c0805c0b85fc801c0b81fc3807c0f80f8000400805c000400805c0801c03807c000000000400000000040000400801c0000000000000000000001000010020170201702e17f200702e17f2e07f2fe7fee05f0fe1ff3e07e07c17c201702e17f200702e07f0e01f03e03e000100201700010020170200700e01f0000000000000000400805c0801c0b85fcb81fcbf9ffb817cbf9ffbf97fbff7fff87fcff9ffdf03f0be5fcb81fcbf9ffb817c3f87fcf81f81f05f0805c0b85fc801c0b81fc3807c0f80f8000000000100200702e07f0e05f2fe7fefe5feffdfffe5feffdffffdffffffff7e7ff7feffef85f2fe7fefe5feffdfffe1ff3fe7ff7c0fc2f97f2e07f2fe7fee05f0fe1fe3e07e07c07c0000000801c03817c3f87f8f97fbff7ffff7fffffffdf7fffffffdffffdffbffbfbffbff7fff97fbff7ffff7fffffffdf9ffdffbffbe17cbf9ffbf97fbff7fff87f8ff1ff1f03f03e01c0000400e01f03e1fe3fc7fc7dffffffff7ffff7feff4ffff7feffefeffeffdffffdffffffff7dffffffff7ffff7feffefeffeffdfffe5feffdffffdffffffff7c7fc7f8ff0f81f00e0040000700f81f81f1ff1fe3fc3fffdffbfd3fbff3fa7d0fbffbff7ff3f7fffffffdffffdffbfd3fffdffbffbfbffbff7ffff7fffffffdf7fffffffdffffdffbfd3e3fc3f87d0380700200000007c07c0fc0f8ff0fe1f40effcfe9fc0e9fd3e87e07dffcff9ff0ffff7feff4feffcfe9f43effeffdffcfdffffffff7ffff7feff4ffff7feff4feffcfe9f40e1fc0e81c0080100000000003e03e07c0387f03a070027f43a074021f41f03f03e7fc3f87d03bff3fa7f03a7f4fa1f81f7ff3fe7fc3fffdffbfd3fbff3fa7d03bff3fa7f03a7f43a07002074020040000000000000001f00e01c0081d008010001d008010000f80f81f00e1fc0e81c009fd0e81d0087d07c0fc0f9ff0fe1f40effcfe9fc0e9fd0e81c009fd0e81d0081d0080100001000000000000000000000070020040000400000000040000000007c038070020740200400074020040003e03e07c0387f03a070027f43a07402074020040007402004000040000000000000000000000000000000010000000000000000000000000000001c008010000100000000010000000001f00e01c0081d008010001d00801000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000070020040000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4708 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4708 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [3, 37, 57, 68, 80, 88, 100, 111]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [128, 129, 131, 140, 151, 171, 205, 211]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [212, 213, 223, 224, 225, 234, 235, 236]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [245, 246, 247, 248, 254, 255, 256, 257]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [258, 259, 265, 266, 267, 268, 269, 270]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [271, 272, 276, 277, 278, 279, 280, 281]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [282, 283, 284, 287, 288, 289, 290, 291]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [292, 293, 294, 295, 296, 297, 298, 299]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [300, 301, 302, 303, 304, 305, 309, 310]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [311, 312, 313, 314, 315, 316, 322, 323]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [324, 325, 326, 327, 334, 335, 336, 337]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [338, 339, 345, 346, 347, 357, 358, 359]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [368, 369, 370, 379, 380, 381, 382, 399]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [410, 419, 421, 422, 430, 441, 442, 450]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [452, 453, 459, 461, 462, 463, 464, 470]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [482, 493, 505, 506, 513, 547, 567, 578]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [589, 607, 618, 630, 638, 650, 661, 681]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [715]
theorem t17 : g17.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17]
#print axioms ok
end SevenProof.SerialCore303
