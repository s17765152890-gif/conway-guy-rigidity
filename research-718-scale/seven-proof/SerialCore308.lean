import MaskPilot
namespace SevenProof.SerialCore308
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 550, 570, 590, 592, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000001000010000170000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000040000400005c000400005c0005c0005fc000000000400000000040000400005c00000000000000000000000000000040000000000000000000000000000000010000100001700010000170001700017f001700017f0017f0007fe000100001700010000170001700017f0000000001000000000100001000017000000000000000000000040000400005c0005c0005fc005c0005fc005fc005ff805fc005ffc01ff8007ff0005c0005fc005c0005fc005fc001ff8000400005c000400005c0005c0005fc00000000000000010000170001700017f0017f0017fe017f0017fe017fe017ffc07ff007fff01ffc003ff0017f0017fe017f0017ff007fe001ffc001700017f001700017f0017f0007fe0000000000400005c0005fc005fc005ff805ff805fff01ff805fff01fff01fffc07ffc07fff80ffc005ff805ff805fff01ffc01fffc07ff000ffc005fc005ff805fc005ff801ff8007ff0000000001700017f0017fe007fe017ffc07ffc07fff01ffc07fff01fff01fffe03ffe03fffc07fe017ffc07ffc07fff01fff01fffe03ff0017fe017fe017ffc07fe007ffc01ffc003ff0000000005fc001ff801fff007ff01fffc07ffc07ffd00ffc07fff80fff80ffff01fff01fffc07ff01fffc07ffc07fff80fff80ffff01ff805fff01fff01fffc07ff007ffc00ffc001fd0000000007fe001ffc01fff003ff01fff403ff403ff4007fe03fffc07ffc07fff01fff01fff403ff01fffe03ffe03fffc07ffc07fff01ffc07fff01fff01fff403ff003ff4007f4000740000000007ff000ffc00ffd001fd00ffd001fd001ff8007ff01fffc01ffc07ffd00ffd00ffd001ff80ffff01fff01fffc07ffc07ffd00ffc07ffd00ffd00ffd001fd001fd0001d0000100000000003ff0007f4007f400074007f400074001ffc003ff007ff4007f403ff4007f4007fe001ffc07fff007ff01fff403ff403ff4007f403ff4007f4007f40007400074000040000000000000001fd0001d0001d000010001d000010000ffc001fd001fd0001d001fd0001d0007ff000ffc01ffd001fd00ffd001fd001fd0001d001fd0001d0001d0000100001000000000000000000000074000040000400000000040000000007f400074000740000400074000040003ff0007f4007f400074007f40007400074000040007400004000040000000000000000000000000000000010000000000000000000000000000001d000010000100000000010000000001fd0001d0001d000010001d00001000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000074000040000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4717 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4717 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [6, 7, 8, 9, 10, 11, 12, 28]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [29, 30, 31, 32, 33, 34, 48, 49]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [50, 51, 52, 53, 54, 71, 72, 73]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [74, 75, 76, 77, 91, 92, 93, 94]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [95, 96, 97, 114, 115, 116, 117, 118]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [119, 120, 131, 132, 133, 134, 135, 136]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [137, 138, 140, 154, 155, 156, 157, 158]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [159, 160, 174, 175, 176, 177, 178, 179]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [180, 196, 197, 198, 199, 200, 201, 202]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [214, 215, 216, 217, 218, 219, 220, 221]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [222, 236, 237, 238, 239, 240, 241, 242]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [243, 244, 245, 256, 257, 258, 259, 260]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [261, 262, 263, 264, 265, 266, 267, 268]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [276, 278, 279, 280, 281, 282, 283, 284]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [286, 287, 288, 289, 290, 291, 292, 293]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [294, 295, 296, 297, 298, 299, 300, 301]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [302, 303, 304, 305, 306, 307, 308, 309]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [310, 311, 312, 313, 314, 325, 326, 327]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [328, 329, 330, 331, 332, 333, 334, 335]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [336, 348, 349, 350, 351, 352, 353, 354]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [355, 356, 370, 371, 372, 373, 374, 375]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [376, 377, 378, 379, 390, 391, 392, 393]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [394, 395, 396, 410, 412, 413, 414, 415]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [416, 417, 418, 419, 430, 432, 434, 435]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [436, 437, 438, 439, 450, 452, 453, 454]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [455, 456, 457, 458, 459, 460, 461, 462]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [473, 474, 475, 476, 477, 478, 479, 496]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [497, 498, 499, 500, 501, 502, 516, 517]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [518, 519, 520, 521, 522, 538, 539, 540]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [541, 542, 543, 544, 558, 559, 560, 561]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [562, 563, 564, 578, 580, 582, 583, 584]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [585, 586, 598, 599, 600, 601, 602, 603]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [604, 621, 622, 623, 624, 625, 626, 627]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [641, 642, 643, 644, 645, 646, 647, 664]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [665, 666, 667, 668, 669, 670, 684, 685]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [686, 687, 688, 689, 690, 706, 707, 708]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [709, 710, 711, 712]
theorem t36 : g36.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36]
#print axioms ok
end SevenProof.SerialCore308
