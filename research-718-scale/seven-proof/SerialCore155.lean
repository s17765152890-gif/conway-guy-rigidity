import MaskPilot
namespace SevenProof.SerialCore155
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 581, 592, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000010000000001000010020070000000000000000000000000000001000000000000000000080000000008000000100380000000000000000000000000000008000400000000040000400805c000400801c0801c03807c000000000400000000040000400821c000000020000000402e000000400e0400801c03e000000000200000000020001000410e201700010020070201702e07f200702e05f0e01f03e03e000100201700010020870200710eb9f000010038100201703f900201702f8700e01f01f000000100b80040010438801e0875cfb81fc801c0b817cb81fcbf97fb817c3f87fcf81f81f01f0805c0ba1fc801c438f7c3887dcffef80805c0be5c0b85fcbfdc0b81fc3fe7c0f80f80f8000805d0fe007821c73ee05fae7ff7fe5fee05f2fe5fefe5feffdfffe1ff3fe7ff7c0fc0f85f2e07f0ffdfee21f73efff3ee7ff7ff7c2e17f2ff7f2fe7feffff0fe1ff3ffbe07c07c0f8002e87fcff817e39f7dff97fffbffbff7fff97fbff7ffff7fffffffff9ffdffbffbe07c0f97fbf87fcffffffb9ffdffffdffbffbfffcbf9ffbffffbff7ffffff8ff9ffdffdf03e07c07c043fe7ff7fe1ffbeffeffdffffdfffffffffdfffffffffffff7feffffeffeffdfffe07e07dffffe7ff7ffff7feffeffffeffdffffffeffdfffffffffffff7fffc7feffeffe703e03e03e073ffbffbff1ffff7ffffffffffffdffbffffffdffbffffbffbff7ffff7ff3ffffdf03f03fffdffbffbffffbff7ffffffffffffdfffffffffdffffdffbffbeffc3ff7ff3fe101f01f03e07dffdffcff8fffffff7feffffeffcfe9fffeffeffdffffdffceffffff9ff0feff4f81f03effeffdffcffffffffff7ffff7feff4ffff7feffeffff4ffdf7ce3f40ff9ff0ba000f81f01f03effe7fc3f87fffbff3fa7f7fa7f43a1f7ff7ff3be7ffbe77c23bfdff87f03a7d0f81f81f7ff3fe7fc3fffdffbfd3fbfd3fa7d03bfd3ff7ff3afd03be71c20f003f85d008000f80f80f81f3fe1fc0e81dfe9fd0e81d3e81d0080fbff9df08e1f78e11c009fc2e81d0087c07c0fc0f9ff0fe1f40eff4fe9fc0e9f40e81c009fc0ef9d7083c008e104001000e8040000007c07c038070fa07402004fe074020040e00400007ceb8470020708200400074020040003e03e07c0387d03a070027f03a0740207002004000740238410004000200000000020000000003e01c00801038010000003a010000000200000001c208010000100000000010000000001f00e01c0081c008010001d0080100001000000000100008000000000000000000000000000000e004000000080000000008000000000000000000400000000000000000000000000000070020040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4423 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4423 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [3, 4, 5, 6, 7, 8, 9, 15]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [16, 17, 18, 19, 20, 24, 25, 37]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [49, 60, 61, 62, 80, 134, 145, 174]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [185, 205, 217, 228, 248, 260, 261, 282]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [288, 289, 290, 291, 292, 293, 300, 301]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [302, 303, 304, 305, 322, 333, 345, 365]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [376, 430, 470, 490, 501, 513, 519, 530]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [531, 532, 533, 544, 556, 557, 567, 568]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [569, 572, 573, 574, 575, 576, 577, 578]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [584, 585, 586, 588, 589, 596, 597, 598]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [599, 600, 601, 607, 608, 609, 610, 611]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [612, 618, 630, 642, 643, 653, 654, 655]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [684, 695, 715]
theorem t12 : g12.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12]
#print axioms ok
end SevenProof.SerialCore155
