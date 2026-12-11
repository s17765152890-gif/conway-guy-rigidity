import MaskPilot
namespace SevenProof.SerialCore259
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 570, 590, 592, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000400000000000000400005c00000000000000000000000000000040000000000000000000000000000000000004000000000000000000200000000000000200012e000000000000100001700000000100201700017f00000000010000000000000010000170000000000000001000000000000001000097000000000000080000b80000000080104b8005ff8000000400805c0005fc00000805c4b85fc001ff8000400005c00000000400805c4005fc000000000400005c00000000400025c002ffc000000200402e0002fe00000412e25d7fe017ffc000201702e17f0007fe00412e17f7fe7fe001ffc201700017f00000201712e17f7007fe000100001700017f001000097100bff00bffe000100b8170bf8003ff0000975ffbfffff01fffe100b85fcbf9ff8017ff8975ff9fffff7ff080ffcb85fc001ff80004b85fdff9fffc07ff0005c0005fc001ff805c402ffdc2fff80ffff0005c2fe5fcffc003ffc402fffffffffff85fffe5c2fe7feffdffc25fffefffffdfffffbff2e17f6fe7fe001ffe0017fe7ffffdfffe03ff0017f0007fe001ffc17f70bffff3fffc0ffff0017f3ff7feffe101fff70bfffffffffff97fffb7f3ff7fffffffcbffffffffffefffff9fdbf9ffbff7ff000fff805fff7ffffeffff05fd001ff8007ff000ffc1fffcfffffbfffc07ffd001ffbfffff7fe5c2ffffcfffffffffffedffffdffbffbff7ffff6fffffffffffe7fffe874ffdfffffbff0017ffc07fffbffffe7fff07fe001ffc003ff0017f41fffefffffdfff403ffe001ffdffbff3fb7f3ffffefffffffffffa7fffffffdff9fdbfffd3fffffffffffa1dfff010ffeffdff9fd001fffe07fff9ffffa1dfd07ff000ffc001fd001ff80ffff7ffffcffd000fff000ffcfedfd0e9ffbfffff7ffffeffff487ff7feffcfe874ffff43ffffffffffe8047ff8007fe7f4fe874001fffe03ffe877fe8047403ff0007f400074001ffc07fff3ff7f43a40003ff0007f43a7fe021ffdfffff3ff5d23ffd003ff3fa7f43a010ffff01fffffbff5d20001ff8003fa1d03a010000fffa01ffa011d20001001fd0001d000010000ffc01dfd0e91d00800001fd0001d0087ff000ffcffdfd0e90400ffc001fd0e81d0080007ffd00ffd748e90400000fe8000e8040080000007fe80074800040000000074000040000000007f400474020040000000074000040003ff0007f43a47402000007f400074020040000003ff4003a41002000000003a000020000000000001d200010000000000000010000000000000001d000010000000000000010000000001fd0001d00801000000001d000010000000000000e9000080000000000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000074000040000000000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4600 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4600 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [6, 17, 37, 40, 88, 89, 108, 110]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [111, 112, 113, 117, 119, 120, 131, 154]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [165, 166, 167, 168, 169, 170, 171, 172]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [173, 174, 175, 177, 191, 192, 193, 194]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [195, 196, 197, 214, 236, 237, 253, 254]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [255, 256, 257, 268, 269, 270, 271, 272]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [273, 274, 275, 276, 277, 278, 279, 291]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [292, 293, 294, 295, 296, 297, 298, 299]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [300, 301, 302, 313, 314, 315, 316, 317]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [318, 319, 320, 321, 322, 323, 325, 333]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [335, 336, 337, 338, 339, 356, 379, 393]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [395, 396, 397, 398, 399, 400, 401, 402]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [416, 417, 418, 419, 420, 421, 422, 423]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [424, 425, 426, 427, 439, 450, 461, 462]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [470, 473, 481, 482, 504, 552, 553, 598]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [599, 607, 610, 627, 629, 630, 678, 680]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [681, 682, 683, 687, 701, 702, 703, 704]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [705, 706, 707, 709, 710, 711, 712]
theorem t17 : g17.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17]
#print axioms ok
end SevenProof.SerialCore259
