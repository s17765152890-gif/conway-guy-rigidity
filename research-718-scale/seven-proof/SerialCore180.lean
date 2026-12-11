import MaskPilot
namespace SevenProof.SerialCore180
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 581, 590, 592, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000010000000000000010020170000000000000000000000000000001000000000000000000080000000000000000100b80000000000000000000000000000008000400000000000000400805c00000000000805c0b85fc000000000400000000000000400825c000000000000000402e00000000000400805c2fe000000000200000000000000000412e201700000000000201702e17f00000200412e17f2fe7fe000100201700000000000201712ebff00000000010020170bf80000100209702e17f3ff000000100b8000000000000020975ffb85fc0000080100b85fcbf9ff80104b8975ff9ffbff7ff0805c0b85fc0000000104b8dfdfffff8000400805c0b85fcffc00805c4baffcbf9ffbff8000805c2fe0000000002004baffffffe7fe00402e05c2fe7feffdffc25d7fefffffdfffffbff2e17f2fe7fe00010025d7feffffffffc201702e17f2fe7feffe02e37f7ffffeffdffdff8002e17f3ff000000100b817fffffffff7ff0170bf97f3ff7ffffeffebfffffffffffffdff9fdbf9ffbff7ff0805c0bfffffffffffffcb85fcbf9ffbff7ff7ff0bfbffffffffffeffcfe800bf9ffbff8000805c2fe5ffffffffffbff85fcffdffbfffff7fe7fffffffffffffeffcfedfcffdfffffbff2e17f2ffffffffffffff6fe7feffdfffffbff3ffcfffffffffff7fe7f43a000ffdffdff8002e17f3ff7ffffffffff9ffe7fefffffdffbff3fb7fffffffffffffa7f43a7fefffffdff9fdbf9ffbffffffffffffff3ff7ffffeffdff9fd0ffeffffffffffd3fa1d008000ffeffcfe800bf9ffbffffffffffefe87ff7ff7feffcfe9fd0e9fffffffffffffe81d0087ff7feffcfedfcffdfffffffffffffebffbfffff7fe7f4fe87407ff7fffffffff40e8040000007fe7f43a000ffdffdffbfffff7f63a03ffbff3fa7f43a074021ffffffffbff5d20040003ff3fa7f43a7fefffffdfffffbff5d21ffdffbff3fa1d03a01003ff3ffffffae90020000000003fa1d008000ffeffcfe9ffae91d00801ff9fd0e81d008010000fffffdfd8e90400000001fd0e81d0087ff7feffcffd748e90400ffcfe9fd0e80400800001fd0effd748200000000000000e8040000007fe7f43a0748200400000fe874020040000000007feba474020000000000074020040003ff3fa7f43a41002000007f43a074020000000000074023a410000000000000000020000000003fa1d00801000000000003a010000000000000001d208010000000000000010000000001fd0e81d00800000000001d0080100000000000000100008000000000000000000000000000000e804000000000000000008000000000000000000400000000000000000000000000000074020040000000000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4463 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4463 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [6, 17, 18, 19, 20, 21, 22, 23]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [24, 25, 26, 27, 28, 29, 31, 35]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [36, 37, 38, 40, 48, 49, 60, 105]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [106, 119, 120, 131, 154, 165, 176, 177]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [185, 188, 245, 247, 248, 256, 258, 259]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [260, 261, 265, 267, 268, 279, 302, 313]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [314, 322, 325, 333, 334, 345, 404, 405]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [416, 439, 450, 461, 462, 470, 472, 473]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [474, 475, 487, 530, 532, 533, 541, 543]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [544, 545, 546, 552, 553, 554, 555, 556]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [557, 558, 559, 561, 562, 563, 564, 565]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [566, 567, 568, 569, 571, 572, 573, 574]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [575, 598, 599, 607, 609, 610, 611, 612]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [613, 614, 615, 616, 617, 618, 619, 621]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [629, 630, 641, 687, 695, 697, 698, 699]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [700, 712]
theorem t15 : g15.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15]
#print axioms ok
end SevenProof.SerialCore180
