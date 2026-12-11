import MaskPilot
namespace SevenProof.SerialCore280
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 550, 570, 590, 592, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000040000400005c00000000000000000000000000000040000000000000000000000000000000000004000000000000000000000000000020000200002e000000000000000001000010000170201700017f000000000000000000010000100001700000000000000000000000001000010000170000000000000000008000080000b8100b8000bf800000000000400005c0805c0805fcb85fc001ff80000000040000400005c0805c0005fc0000000000000040000400005c0005c0005fc00000000000200002e0402e0402fe5c2fe000ffc00000100201702017f2e17f2e17fefe7fe001ffc0010000170201702017f2e17f0007fe0000000010000170001700017f0017f0007fe00000080100b8100bf970bf970bff7f3ff000ffe000805c0b85fcb85ffbf9ffbf9fffff7ff000ffc805c0805fcb85fcb85ffbf9ff8007ff000400005c0005fc005fc005ff801ff8007ff000402e05c2fe5c2ffdfcffdfcfffffbff8007fe402e17f2fe7fefe7ffffdffffdfffffbff2017f6e17f2e17fefe7fefe7ffffdffc003ff001700017f0017fe017fe007ffc01ffc003ff00170bf97f3ff7f3ffffeffffefffffdff900bfb70bf9ffbff7ffff7fffffffffeffdff9fdb85fdbf9ffbf9fffff7ffff7ffffeffc005fd005fc005ff801fff01fff007ffc00ffc005fd005fcffdffbffffbfffff7ffff7feffcfedc2fedfcffdffffffffffffffffff7fe7f6fe876fe7feffdffffdfffffbffffbff7fe7f4017f4007fe007ffc01fff01fff003ff4007f4017f4007fefffffdffffdfffff3fbff3fb7f43b7f3ff7feffffffffffdffffdffbff3fa1dbfa013ff7ffffeffffefffff9fdff9fd3fa1d001ff8007ff007ffc00ffd00ffd001fd0001d001ff8007ff7ffffcfeffcfeffd0e9fd0edfd009ffbfffff7ffff7ffffcfeffcfe9fd0e804ffc003ffbffffe7f7fe7f7fe874fe8740e804001ffc003ff003ff4007f4007f40007400004001ffc003ff3fbff43a7f43a7f402074027fe001ffdfffff3fbff3fbff43a7f43a07402000ffe001ff9fdffa1d3fa1d3fa0103a01002000000ffc001fd001fd0001d0001d00001000000000ffc001fd0e9fd0081d0081d000010007ff000ffcfeffd0e9fd0e9fd0081d008010000007fe000fe874fe8040e8040e800008000000000007f400074000740000400004000000000000007f400074020740000400004000000003ff0007f43a7f4020740207400004000000000003fa0003a0103a0000200002000000000000000001d000010000100000000000000000000000001d000010000100000000000000000001fd0001d0081d0000100001000000000000000000e8000080000800000000000000000000000000004000000000000000000000000000000000000400000000000000000000000000000074000040000400000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4640 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4640 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [37, 48, 49, 57, 60, 68, 70, 71]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [72, 73, 77, 80, 88, 89, 100, 111]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [131, 154, 174, 185, 196, 197, 205, 207]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [208, 209, 210, 211, 212, 213, 214, 215]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [217, 225, 227, 228, 229, 230, 231, 232]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [233, 234, 235, 236, 237, 248, 249, 250]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [251, 252, 253, 254, 255, 256, 257, 271]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [272, 273, 274, 275, 276, 277, 278, 279]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [293, 294, 295, 296, 297, 298, 299, 313]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [314, 315, 316, 317, 318, 319, 320, 321]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [322, 333, 335, 336, 337, 338, 339, 340]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [341, 342, 343, 344, 345, 353, 355, 356]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [357, 358, 359, 360, 361, 362, 363, 365]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [373, 375, 376, 377, 378, 379, 380, 381]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [382, 383, 384, 385, 396, 419, 439, 461]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [462, 470, 481, 482, 490, 493, 501, 503]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [504, 505, 506, 513, 521, 522, 533, 544]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [607, 618, 629, 630, 638, 640, 641, 642]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [643, 647, 650, 658, 660, 661, 662, 663]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [664, 665, 666, 667, 669, 670, 681, 704]
theorem t19 : g19.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19]
#print axioms ok
end SevenProof.SerialCore280
