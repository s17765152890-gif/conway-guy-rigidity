import MaskPilot
namespace SevenProof.SerialCore207
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 570, 581, 590, 592, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000010020170000000000000000000000000000001000000000000000000000000000000000080100b80000000000000000000000000000008000000000000000000000000000000000400805c0b85fc000000000000000000000000400805c000000000000000000000000000200402e05c2fe000000000000000000000000200402e000000000000000000000000000100201702e17f2fe7fe000000000000000000100201702e17f000000000000000000000000100b8170bf97f3ff000000000000000000080100b8170bf8000000000000000000000000805c0b85fcbf9ffbff7ff0000000000000400805c0b85fcbf9ff8000000000000000000400805c2fe5fcffdffbff8000000000000000402e05c2fe5fcffc000000000000000000200402e17f2fe7feffdfffffbff0000000000201702e17f2fe7feffdffc000000000000100201702e17f3ff7fefffffdff800000000000020170bf97f3ff7feffe000000000000000100b8170bf9ffbff7fffffffdff9fd0000000100b85fcbf9ffbff7ffffeffc0000000000805c0b85fcbf9ffbfffffffeffcfe8000000000000b85fcffdffbfffff7fe0000000000000805c2fe5fcffdffffffff7feffcfe87400000005c2fe7feffdffffffff7fe7f40000000402e17f2fe7feffdfffffbff7fe7f43a0000000000002fe7feffffffffbff3fa0000000000002e17f3ff7fefffffdffbff3fa7f43a01000000017f3ff7fffffffdffbff3fa1d0000000170bf9ffbff7fffffffdff9fd3fa1d0080000000000003ff7ffffeffdff9fd0e8000000000000bf9ffbfffffffeffcfe9fd0e81d0080000000001ffbfffff7feffcfe9fd0e80400000005fcffdffffffff7feffcfe8740e8040000000000000003ffbff7fe7f4fe874020000000000000ffdfffffbff7fe7f43a074020040000000000001ffdffbff3fa7f43a0740200000000007fefffffdffbff3fa7f43a010020000000000000000001ff9fd3fa1d03a010000000000000000ffeffdff9fd3fa1d008010000000000000000000ffcfe9fd0e81d0080100000000000007ff7feffcfe9fd0e81d008000000000000000000000000fe8740e8040080000000000000000007fe7f4fe8740e8040000000000000000000000007f43a074020040000000000000000003ff3fa7f43a074020040000000000000000000000000003a010020000000000000000000000003fa1d03a010020000000000000000000000000001d008010000000000000000000000001fd0e81d0080100000000000000000000000000000000008000000000000000000000000000000e804008000000000000000000000000000000000400000000000000000000000000000074020040000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4523 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4523 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [17, 28, 29, 37, 39, 40, 41, 42]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [43, 44, 45, 46, 47, 48, 49, 50]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [51, 52, 53, 54, 55, 56, 57, 58]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [59, 60, 61, 62, 63, 64, 65, 66]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [67, 68, 69, 70, 71, 72, 73, 74]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [75, 76, 77, 78, 79, 80, 81, 82]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [83, 84, 85, 86, 87, 88, 89, 91]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [95, 96, 97, 98, 100, 108, 109, 120]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [131, 154, 165, 176, 177, 185, 187, 188]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [196, 198, 199, 200, 201, 205, 207, 208]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [209, 210, 211, 212, 213, 214, 216, 217]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [218, 219, 220, 221, 222, 223, 224, 225]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [226, 227, 228, 229, 230, 231, 232, 233]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [234, 235, 236, 237, 238, 239, 240, 241]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [242, 243, 244, 245, 246, 248, 256, 257]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [268, 302, 313, 324, 325, 333, 335, 336]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [337, 338, 342, 344, 345, 346, 347, 348]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [349, 350, 351, 352, 353, 354, 355, 356]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [357, 358, 359, 360, 361, 362, 363, 364]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [365, 366, 367, 368, 369, 370, 371, 372]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [373, 374, 376, 380, 381, 382, 383, 385]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [393, 394, 405, 416, 450, 461, 462, 470]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [472, 473, 481, 483, 484, 485, 486, 490]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [492, 493, 494, 495, 496, 497, 498, 499]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [501, 502, 503, 504, 505, 506, 507, 508]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [509, 511, 512, 513, 514, 515, 516, 517]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [518, 519, 520, 521, 522, 523, 524, 525]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [526, 527, 528, 529, 530, 531, 532, 533]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [534, 535, 536, 537, 538, 539, 540, 541]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [542, 543, 544, 545, 546, 547, 548, 549]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [551, 552, 553, 564, 598, 609, 610, 618]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [620, 621, 622, 623, 627, 629, 630, 631]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [632, 633, 634, 635, 636, 637, 638, 639]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [640, 641, 642, 643, 644, 645, 646, 647]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [648, 649, 650, 651, 652, 653, 654, 655]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [656, 657, 658, 659, 660, 661, 662, 663]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [664, 665, 666, 667, 668, 669, 670, 671]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [672, 673, 674, 675, 676, 677, 678, 679]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [681, 689, 690, 701]
theorem t38 : g38.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38]
#print axioms ok
end SevenProof.SerialCore207
