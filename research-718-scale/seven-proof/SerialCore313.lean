import MaskPilot
namespace SevenProof.SerialCore313
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 550, 581, 590, 592, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000040000000805c000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000100000000010000000201700000020170000402e17f0000000001000000000100000002017000000000000000000000000000000100000000000000000000000000000000040000000805c000000805c000100b85fc00100b85fc00170bf9ff8000000805c000000805c000100b85fc000000000400000000040000000805c0000000000000000000001000000020170000402e17f000402e17f0005c2ff7fe005c2fe7ff005fcffdffc000402e17f000402e17f0005c2fe7fe000000201700000020170000402e17f0000000000000000000805c000100b85fc00170bfdff80170bf9ff8017fbfffff017f3fffffc07feffeffc00170bfdff80170bf9ffc017f3ff7ff000100b85fc00100b85fc00170bf9ff8000000000000000402e17f0005c2fe7fe005fefffffc05fcffdffc05ffffffff01ffffffffe07ff7fe7fe005fefffffc05fcffffff01ffbffbff0005c2ff7fe005c2fe7fe005fcffdffc00000000000000170bf9ff8017f3ff7ff017fffffffc07feffeffc07ffffffff81fffffffff03ff3ff7ff017fffffffc07ffffffff81ffdff9ff8017fbfffff017f3ff7ff007feffeffc000000000000005fcffdffc01ffbffbff01ffffffff407ff7fe7fe07ffffffffc0fffffffff01ffbffbff01ffffffffe07ffffffffc0ffcffdffc05ffffffff01ffbffbff007ff7fe7f4000000000000007feffeffc01ffdff9fd01fffffbfd003ff3ff7ff03ffffffffc07fffffffd01ffdff9ff81fffffffff03ffffffffc07feffeffc07fffffffd01ffdff9fd003ff3fa1d0000000000000007ff7fe7f400ffcfe87400ffdfe874001ffbffbff01fffffe7f407ffffeff400ffcffdffc0fffffffff01ffffffff407ff7fe7f407ffffeff400ffcfe874001fd0e8040000000000000003ff3fa1d0007f43a010007f43a010001ffdff9fd007ff3fa1d003ff7fa1d0007feffeffc07fffff9fd01fffffbfd003ff3fa1d003ff7fa1d0007f43a01000074020000000000000000001fd0e8040001d008000001d008000000ffcfe874001fd0e804001fd0e8040007ff7fe7f401ffcfe87400ffdfe874001fd0e804001fd0e8040001d0080000001000000000000000000000074020000000400000000040000000007f43a010000740200000074020000003ff3fa1d0007f43a010007f43a01000074020000007402000000040000000000000000000000000000000010000000000000000000000000000001d008000000100000000010000000001fd0e8040001d008000001d00800000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000074020000000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4728 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4728 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [6, 17, 18, 19, 20, 21, 22, 23]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [60, 61, 62, 63, 64, 65, 103, 104]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [105, 106, 107, 108, 119, 120, 131, 143]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [144, 145, 146, 147, 148, 149, 151, 185]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [186, 187, 188, 189, 190, 191, 202, 214]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [225, 226, 227, 228, 229, 230, 231, 232]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [233, 245, 256, 257, 265, 267, 268, 269]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [270, 271, 272, 273, 274, 275, 276, 277]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [278, 279, 280, 281, 282, 283, 284, 286]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [287, 288, 289, 290, 291, 292, 293, 294]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [295, 296, 297, 298, 299, 300, 301, 302]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [303, 304, 305, 306, 307, 308, 309, 310]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [311, 312, 313, 314, 315, 316, 317, 318]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [319, 320, 321, 322, 323, 324, 325, 336]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [348, 359, 360, 361, 362, 363, 364, 365]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [366, 367, 379, 390, 391, 399, 401, 402]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [403, 404, 405, 406, 407, 430, 439, 441]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [442, 443, 444, 445, 446, 447, 448, 449]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [450, 461, 462, 473, 485, 486, 487, 488]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [489, 490, 527, 528, 529, 530, 531, 532]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [533, 567, 569, 571, 572, 573, 574, 575]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [598, 599, 610, 611, 612, 613, 614, 615]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [653, 654, 655, 656, 657, 658, 695, 696]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [697, 698, 699, 700, 701, 712]
theorem t23 : g23.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23]
#print axioms ok
end SevenProof.SerialCore313
