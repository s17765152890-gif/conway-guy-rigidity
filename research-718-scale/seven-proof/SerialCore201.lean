import MaskPilot
namespace SevenProof.SerialCore201
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 550, 581, 590, 592, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000001000010020170000000000000000000000000000001000000000000000000000000000008000000100b800000000000000000000000000000080000000000000000000000040000400805c0805c0b85fc000000000000000000040000400805c0000000000000000020000000402e0400805c2fe000000000000000000020000000402e0000000000000000010020170201702e17f2e17f2fe7fe000000001000010020170201702e17f00000000000000100b810020170bf9702e17f3ff0000000008000000100b800020170bf800000000000000805c0b85fcb85fcbf9ffbf9ffbff7ff000400805c0805c0b85fcb85fcbf9ff800000000400805c2fe5c0b85fcffdfcbf9ffbff800000402e0000805c2fe000b85fcffc00000000200402e17f2fe7fefe7feffdffffdfffffbff201702e17f2e17f2fe7fefe7feffdffc00100201702e17f3ff7f2ff7feffffeffdffdff80020170bf8002e17f3ff002fe7feffe00000100b8170bf9ffbff7ffff7ffffffffffffdff9fdb85fcbf9ffbf9ffbff7ffff7ffffeffc805c0b85fcbfdffbffffbffffffffffffeffcfe800b85fcffc00bf9ffbff803ff7ff7fe000805c2fe5fcffdffffffffffffffffff7feffcfedf6fe7feffdffffdfffffffffffff7fe7f6e17f2fe7feffffffffffffffffffbff7fe7f43a002fe7feffe00ffdffdff803ffbff3fa002e17f3ff7feffffffffffffffffffbff3fa7f43b7f3ff7ffffffffffffdffffdffbff3fb7dbf9ffbff7fffffffffffffffffdff9fd3fa1d008003ff7ff7fe00ffeffcfe801ff9fd0e800bf9ffbffffffffffffeffffeffdfe9fd0e81d009ffbfffff7ffff7feffcfeffcfe9fd0edfcffdfffffffffffff7ffff7feffcfe8740e804000003ffbff3fa007fe7f43a000fe87402000ffdffdffbffffbff7fa7f7fe7f43a07402004001ffdffbff3fbff3fa7f43a7f43a074027fefffffdffffdffbff3fbff3fa7f43a01002000000001ff9fd0e8003fa1d0080003a01000000ffeffcfe9fdff9fd0e81d3fa1d00801000000000ffcfe9fd0e9fd0e81d0081d008010007ff7feffcfeffcfe9fd0e9fd0e81d00800000000000000fe874020000e80400000008000000007fe7f43a074fe874020040e804000000000000007f43a074020740200400004000000003ff3fa7f43a7f43a0740207402004000000000000000003a010000000200000000000000000003fa1d0080103a0100000002000000000000000001d008010000100000000000000000001fd0e81d0081d00801000010000000000000000000000008000000000000000000000000000000e804000000080000000000000000000000000000400000000000000000000000000000074020040000400000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4503 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4503 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [6, 17, 18, 19, 20, 21, 22, 23]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [24, 25, 37, 48, 49, 57, 59, 60]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [61, 62, 63, 64, 65, 66, 67, 68]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [69, 71, 75, 76, 77, 78, 80, 88]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [89, 100, 111, 185, 196, 197, 205, 207]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [208, 216, 218, 219, 220, 221, 225, 228]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [236, 237, 248, 302, 322, 333, 344, 345]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [353, 356, 362, 365, 373, 374, 385, 396]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [470, 481, 482, 490, 492, 493, 501, 503]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [504, 505, 506, 512, 513, 514, 515, 516]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [517, 518, 519, 521, 522, 523, 524, 525]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [526, 527, 528, 529, 530, 531, 532, 533]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [544, 556, 567, 568, 569, 571, 572, 573]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [574, 575, 598, 599, 607, 609, 610, 611]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [612, 613, 614, 615, 616, 617, 618, 629]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [630, 638, 640, 641, 642, 643, 647, 649]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [650, 651, 652, 653, 654, 655, 656, 657]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [658, 659, 661, 669, 670, 681]
theorem t17 : g17.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17]
#print axioms ok
end SevenProof.SerialCore201
