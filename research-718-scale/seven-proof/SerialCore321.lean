import MaskPilot
namespace SevenProof.SerialCore321
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 581, 587, 590, 592, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000020970000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000825c0000000000000104baffc000000000400000000000000000825c00000000000000000000000000000040000000000000000000000000000000000000000209700000000000000412ebff00000000010025d7ffffe000000209700000000000000412ebff00000000010000000000000000020970000000000000000000000000000000000000104baffc000000000000975fffff8000000825c4bffffffff000104baffc000000000400975fffff8000000825c0000000000000104baffc0000000000000000000000000000000000025d7ffffe000000000012ffffffffc000412ebff7fffffffff0025d7ffffe000000209712ffffffffc000412ebff00000000000025d7ffffe00000000000000000000000000000000004bffffffff00000000005fffffffffc00975ffffffffffffffd04bffffffff000104baffdfffffffffc00975fffff800000000004bffffffff00000000000000000000000000000000017fffffffff00000000017fffffffff412fffffffffffffffff417fffffffff0025d7ffffffffffffff412ffffffffc00000000017fffffffff0000000000000000000000000000000005fffffffffd0000000001fffffffffd05ffffffffffffffffe905fffffffffd04bffffffffffffffffd05fffffffffc0000000005fffffffffd0000000000000000000000000000000007fffffffff40000000001ffffffffa417ffffffffffffff5d2007fffffffff417ffffffffffffffffa417fffffffff40000000007fffffffff40000000000000000000000000000000007fffffffe900000000000fffffd74801fffffffffdffae9040007fffffffe905ffffffffffffffd74801fffffffffd00000000007fffffffe900000000000000000000000000000000003fffff5d20000000000007feba410001ffffffffa474820000003fffff5d2007fffffffff7feba410001ffffffffa400000000003fffff5d2000000000000000000000000000000000001ffae90400000000000001d208000000fffffd748010000000001ffae9040007fffffffe91d208000000fffffd748000000000001ffae904000000000000000000000000000000000000074820000000000000000040000000007feba410000000000000074820000003fffff5d20040000000007feba41000000000000007482000000000000000000000000000000000000000010000000000000000000000000000001d208000000000000000010000000001ffae90400000000000001d20800000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000074820000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4765 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4765 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [20, 22, 23, 24, 25, 26, 28, 29]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [31, 100, 102, 103, 104, 105, 106, 108]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [148, 149, 150, 151, 152, 153, 154, 155]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [156, 157, 158, 159, 160, 161, 162, 163]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [164, 165, 166, 167, 168, 169, 170, 171]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [172, 173, 174, 175, 176, 177, 178, 179]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [180, 181, 182, 183, 184, 185, 186, 188]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [228, 230, 231, 232, 233, 234, 235, 236]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [237, 238, 239, 240, 241, 242, 243, 244]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [245, 246, 247, 248, 249, 250, 251, 252]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [253, 254, 255, 256, 257, 258, 259, 260]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [261, 262, 263, 264, 265, 266, 267, 268]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [269, 270, 271, 272, 273, 274, 275, 276]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [277, 278, 279, 280, 281, 282, 283, 284]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [286, 287, 288, 289, 290, 291, 292, 293]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [294, 295, 296, 297, 298, 299, 300, 301]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [302, 303, 304, 305, 306, 307, 308, 309]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [310, 311, 312, 313, 314, 315, 316, 317]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [318, 319, 320, 321, 322, 323, 324, 325]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [326, 327, 328, 329, 330, 331, 332, 333]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [334, 335, 336, 337, 338, 339, 340, 341]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [342, 343, 344, 345, 346, 347, 348, 349]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [350, 351, 352, 353, 354, 355, 356, 357]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [358, 359, 360, 361, 362, 402, 404, 405]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [406, 407, 408, 409, 410, 411, 412, 413]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [414, 415, 416, 417, 418, 419, 420, 421]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [422, 423, 424, 425, 426, 427, 428, 429]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [430, 431, 432, 434, 435, 436, 437, 438]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [439, 440, 441, 442, 443, 444, 479, 481]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [482, 484, 485, 486, 487, 488, 490, 552]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [556, 558, 559, 561, 562, 563, 564, 565]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [566, 567, 568, 569, 610, 612, 613, 614]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [615, 616, 618, 687, 689, 690, 692, 693]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [694, 695, 696, 698]
theorem t33 : g33.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33]
#print axioms ok
end SevenProof.SerialCore321
