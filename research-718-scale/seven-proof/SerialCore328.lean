import MaskPilot
namespace SevenProof.SerialCore328
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [550, 581, 587, 590, 592, 593, 594]
def d : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000209700000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000825c000104baffc000000000000000000040000000825c000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000020970000412ebff0025d7ffffe000000001000000020970000412ebff0000000000000000000100000002097000000000000000000000000000000000000000000000000000000000104baffc00975fffff84bffffffff000000825c000104baffc00975fffff80000000040000000825c000104baffc000000000000000000000000000000000000000000000000000000025d7ffffe12ffffffffd7fffffffff000412ebff0025d7ffffe12ffffffffc0000020970000412ebff0025d7ffffe0000000000000000000000000000000000000000000000000000004bffffffff5fffffffffdfffffffffd00975fffff84bffffffff5fffffffffc00104baffc00975fffff84bffffffff0000000000000000000000000000000000000000000000000000017fffffffff7fffffffff7fffffffff412ffffffffd7fffffffff7fffffffff4025d7ffffe12ffffffffd7fffffffff000000000000000000000000000000000000000000000000000005fffffffffdfffffffffd7fffffffe905fffffffffdfffffffffdfffffffffd04bffffffff5fffffffffdfffffffffd000000000000000000000000000000000000000000000000000007fffffffff5ffffffffa43fffff5d2017fffffffff7fffffffff5ffffffffa417fffffffff7fffffffff7fffffffff4000000000000000000000000000000000000000000000000000007fffffffe90fffffd74801ffae904001fffffffffd7fffffffe90fffffd74805fffffffffdfffffffffd7fffffffe90000000000000000000000000000000000000000000000000000003fffff5d2007feba4100007482000001ffffffffa43fffff5d2007feba410007fffffffff5ffffffffa43fffff5d200000000000000000000000000000000000000000000000000000001ffae9040001d2080000001000000000fffffd74801ffae9040001d208000007fffffffe90fffffd74801ffae90400000000000000000000000000000000000000000000000000000000074820000000400000000000000000007feba410000748200000004000000003fffff5d2007feba410000748200000000000000000000000000000000000000000000000000000000000010000000000000000000000000000001d208000000100000000000000000001ffae9040001d208000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000074820000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4805 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4805 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [20, 60, 62, 63, 64, 65, 66, 68]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [69, 71, 106, 108, 148, 188, 190, 191]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [192, 193, 194, 195, 196, 197, 198, 199]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [200, 201, 202, 203, 204, 205, 206, 207]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [208, 209, 210, 211, 212, 213, 214, 215]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [216, 217, 218, 219, 220, 221, 222, 223]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [224, 225, 226, 227, 228, 229, 230, 231]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [232, 233, 234, 235, 236, 237, 238, 239]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [240, 241, 242, 243, 244, 245, 246, 247]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [248, 249, 250, 251, 252, 253, 254, 255]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [256, 257, 258, 259, 260, 261, 262, 263]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [264, 265, 266, 267, 268, 269, 270, 271]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [272, 273, 274, 275, 276, 277, 278, 279]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [280, 281, 282, 283, 284, 286, 287, 288]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [289, 290, 291, 292, 293, 294, 295, 296]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [297, 298, 299, 300, 301, 302, 303, 304]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [305, 306, 307, 308, 309, 310, 311, 312]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [313, 314, 315, 316, 317, 318, 319, 320]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [321, 322, 323, 324, 325, 326, 327, 328]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [329, 330, 331, 332, 333, 334, 335, 336]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [337, 338, 339, 340, 341, 342, 343, 344]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [345, 346, 347, 348, 349, 350, 351, 352]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [353, 354, 355, 356, 357, 358, 359, 360]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [361, 362, 363, 364, 365, 366, 367, 368]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [369, 370, 371, 372, 373, 374, 375, 376]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [377, 378, 379, 380, 381, 382, 383, 384]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [385, 386, 387, 388, 389, 390, 391, 392]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [393, 394, 395, 396, 397, 398, 399, 400]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [401, 402, 442, 444, 479, 481, 482, 484]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [485, 486, 487, 512, 516, 518, 519, 521]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [522, 523, 524, 525, 526, 527, 528, 530]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [610, 612, 647, 649, 650, 652, 653, 654]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [655, 656, 658, 698]
theorem t32 : g32.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32]
#print axioms ok
end SevenProof.SerialCore328
