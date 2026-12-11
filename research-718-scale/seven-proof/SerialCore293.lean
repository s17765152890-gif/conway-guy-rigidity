import MaskPilot
namespace SevenProof.SerialCore293
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 581, 587, 590, 592, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000825c00000000000000000000000000000040000000000000000000000000000000000004000000000000000000000000000000000000412e000000000000000000000000000000200412ebff0000000000000000000000000002097000000000000000000000000000000100209700000000000000000000000000000010020975ff800000000000000000000000000104b8975fffff800000000000000000000080104baffc000000000000000000000000000825c4baffc000000000000000000000000000825c4bafffffc000000000000000000000400825d7feffffffffc000000000000000000412e25d7ffffe000000000000000000000000412ebff7ffffe000000000000000000000000412ebff7fffffffe000000000000000000209712ebfffffffffffffc00000000000000020975ffbffffffff00000000000000000000000975fffffffffff00000000000000000000000975fffffffffffffe000000000000000104baffdffffffffffffffff4000000000000004baffffffffffffff00000000000000000000012ffffffffffffff00000000000000000000012ffffffffffffffffa0000000000000025d7ffffffffffffffffffffd0000000000000097fffffffffffffffd0000000000000000000005ffffffffffffffd0000000000000000000005ffffffffffffffffe800000000000004bffffffffffffffffffffffa400000000000002fffffffffffffffff40000000000000000000017ffffffffffffff40000000000000000000017fffffffffffffffd2000000000000017ffffffffffffffffffffd74800000000000000bfffffffffffffffe90000000000000000000001fffffffffffffe90000000000000000000001fffffffffffffeba4000000000000005ffffffffffffffff7feba410000000000000000ffffffffffffff5d200000000000000000000001fffffffffff5d200000000000000000000001ffffffffbff5d2080000000000000007fffffffffffffae91d208000000000000000000ffffffffdffae904000000000000000000000000fffffdffae904000000000000000000000000fffffd748e9040000000000000000007fffffffeffd74820040000000000000000000007ffffeba474820000000000000000000000000007feba474820000000000000000000000000007feba410020000000000000000000003fffff5d23a410000000000000000000000000003ff5d208010000000000000000000000000000001d208010000000000000000000000000000001d208000000000000000000000000001ffae904008000000000000000000000000000000e9040000000000000000000000000000000000004000000000000000000000000000000000000400000000000000000000000000000074820000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4688 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4688 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [46, 48, 49, 51, 52, 53, 54, 55]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [56, 57, 58, 59, 60, 61, 62, 63]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [64, 65, 66, 67, 68, 69, 70, 71]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [72, 73, 74, 75, 76, 77, 78, 79]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [80, 81, 82, 83, 84, 85, 86, 87]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [88, 89, 90, 91, 92, 93, 94, 95]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [96, 97, 98, 99, 100, 101, 102, 103]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [104, 105, 106, 108, 177, 179, 180, 181]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [182, 183, 184, 185, 186, 187, 188, 189]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [190, 191, 192, 193, 194, 195, 196, 197]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [198, 199, 200, 201, 202, 203, 204, 205]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [206, 207, 208, 209, 210, 211, 212, 213]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [214, 215, 216, 217, 218, 219, 220, 221]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [222, 223, 224, 225, 226, 227, 228, 229]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [230, 231, 232, 233, 234, 235, 236, 237]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [238, 239, 240, 241, 242, 243, 244, 245]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [246, 247, 248, 249, 250, 251, 252, 253]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [254, 255, 256, 257, 258, 259, 260, 261]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [262, 263, 265, 325, 327, 328, 329, 330]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [331, 332, 333, 334, 335, 336, 337, 338]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [339, 340, 341, 342, 343, 344, 345, 346]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [347, 348, 349, 350, 351, 352, 353, 354]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [355, 356, 357, 358, 359, 360, 361, 362]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [363, 364, 365, 366, 367, 368, 369, 370]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [371, 372, 373, 374, 375, 376, 377, 378]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [379, 380, 381, 382, 383, 384, 385, 386]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [387, 388, 389, 390, 391, 392, 393, 394]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [395, 396, 397, 398, 399, 400, 401, 402]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [403, 404, 405, 406, 407, 408, 409, 410]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [411, 413, 479, 481, 482, 484, 485, 486]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [487, 488, 489, 490, 491, 492, 493, 494]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [495, 496, 497, 498, 499, 500, 501, 502]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [503, 504, 505, 506, 507, 508, 509, 511]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [512, 513, 514, 515, 516, 517, 518, 519]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [520, 521, 522, 523, 524, 525, 526, 527]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [528, 529, 530, 531, 532, 533, 534, 535]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [536, 537, 538, 539, 541, 627, 629, 633]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [635, 636, 638, 639, 640, 641, 642, 643]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [644, 645, 646, 647, 648, 649, 650, 651]
theorem t38 : g38.all p=true := by decide
def g39 : List Nat := [652, 653, 654, 655, 656, 657, 658, 659]
theorem t39 : g39.all p=true := by decide
def g40 : List Nat := [660, 661, 662, 663, 664, 665, 666, 667]
theorem t40 : g40.all p=true := by decide
def g41 : List Nat := [668, 669, 670, 671, 672, 673, 674, 675]
theorem t41 : g41.all p=true := by decide
def g42 : List Nat := [676, 677, 678, 679, 680, 681, 682, 683]
theorem t42 : g42.all p=true := by decide
def g43 : List Nat := [684, 685, 686, 687, 688, 689, 690, 691]
theorem t43 : g43.all p=true := by decide
def g44 : List Nat := [692, 693, 694, 695, 696, 698]
theorem t44 : g44.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38 ++ g39 ++ g40 ++ g41 ++ g42 ++ g43 ++ g44
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39,t40,t41,t42,t43,t44]
#print axioms ok
end SevenProof.SerialCore293
