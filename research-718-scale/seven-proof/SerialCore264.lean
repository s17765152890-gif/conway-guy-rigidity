import MaskPilot
namespace SevenProof.SerialCore264
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 581, 590, 592, 593, 594]
def d : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000100000000000000000201700000000000000000000000000000010000000000000000000000000000000000001000000000000000000080000000000000000104b8000000000000000805c0000000000080100b85fc000000000400000000000000000805c000000000000000400000000000000400825c000000000000000402e00000000000400825d7fe000000000200402e17f00000000412e05c2fe7fe000000201700000000000200412e17f000000000100201700000000000201712ebff00000000010020170bf80000000209712ebfffff000000100b8170bf9ff8010020975ff97f3ff7ff080100b85fc0000000104b8975ff9ff8000000805c0b85fc0000000104b8dfdfffff8000000805c0b85fcffc0000104baffdffffffff8400805c2fe5fcffdffc25c4bafffffdffbffbff2e05c2fe7fe00000825d7fefffffdffc000402e17f2fe7fe00000025d7feffffffffc000402e17f2fe7feffe10025d7fffffffffffff9702e17f3ff7feffeffebff7ffffffffffdff9fdbf97f3ff7ff00012ebffffffffffeffc00170bf9ffbff7ff000100bfffffffffffffc00170bf9ffbff7ff7fe5c0bfffffffffffffffedfcbf9ffbfffff7ff7fffffffffffffeffcfedfcffdffbffbff0005fffffffffffffe7f4005fcffdfffffbff0005c2ffffffffffffff4005fcffdfffffbff3fb7f2ffffffffffffffffe7feffdffdffbff3ffffffffffffffffa7f6fe7fefffffdff9fd0017fffffffffffffa1d0007fefffffdff9fd0017f3fffffffffffffd0007feffeffdff9fdbf9ffbffffffffffffff7ff7ffffeffcfe9fdbfffffffffffffffe81d3ff7ff7feffcfe874001fffffffffffffe8040007ff7feffcfe874001ffbffffffffffeba40007ff7fe7f4fedfcffdfffffffffff7febffbffbff7fe7f43a074ffffffffffffff5d20043ffbff3fa7f43a010001ffffffffbff5d20000003ff3fa7f43a010001ffdfffffbff5d20800003ff3fa1d03a7feffeffdfffffae91d21ffdff9fd3fa1d008010ffffffffdffae90400001ff9fd0e81d008000000fffffdfd8e90400000001fd0e81d008000000ffcffd748e90400000001fd0e8040087ff7fe7f4ffd748200400ffcfe8740e8040000007ffffeba4748200000000fe874020040000000007feba474020000000000074020040000000007f43a410020000000000074020000003ff3fa1d03a41000000007f43a010020000000003ff5d20801000000000003a010000000000000001d208010000000000000010000000000000001d008000000000000000010000000001fd0e80400800000000001d008000000000000000e9040000000000000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000074020000000000000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4611 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4611 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [6, 17, 28, 29, 97, 99, 100, 108]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [111, 119, 120, 131, 154, 165, 166, 174]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [176, 177, 178, 179, 180, 181, 182, 183]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [184, 185, 186, 188, 245, 247, 248, 249]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [250, 254, 256, 257, 258, 259, 260, 261]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [262, 263, 264, 265, 266, 267, 268, 279]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [302, 313, 314, 322, 324, 325, 326, 327]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [328, 329, 330, 331, 332, 333, 334, 336]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [344, 345, 402, 404, 405, 406, 407, 408]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [409, 410, 411, 412, 413, 414, 415, 416]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [427, 439, 450, 461, 462, 470, 473, 481]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [482, 493, 552, 564, 598, 599, 607, 609]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [610, 618, 621, 687, 689, 690, 691, 692]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [693, 694, 698, 700, 701, 712]
theorem t13 : g13.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13]
#print axioms ok
end SevenProof.SerialCore264
