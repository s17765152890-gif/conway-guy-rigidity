import MaskPilot
namespace SevenProof.SerialCore130
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 570, 581, 590, 592]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000400000000040000400805000000000000000000000000000000040000000000000000002000000000200002004028000000000000000000000000000000200010000000001000010020140001002014020140281500000000001000000000100001002094000000008000080100a000080100a0100a0140a8000000000080000000008000480104a080500004008050080500a054080500a0544a0540a8144000040080500004008250082504a2d4002004028040280502a040280502a2502a0540a2000020040280012004128241682516a281502014028150281502a151281512a3516a0550a2114020140289502094128b5128b516aad100a0140a8140a8150a8940a8951a8b502a85108a0100a0144a8905a0945a8b45e8b5568a8540a0540a8544a8554a8d45a8d55a8b556885508a0540a2544aad44a2d45aaf45aab556aa4502a0542a2542aa546a2d44aad45aab442a84502a0512a2556a2d17a2d57a2f55aab5562a1502a1552a3556a3556a2d57a2d55a2b552285502a9512ab556abd16abd57aad55aab552a81502a951aab512ab516abd16aad55aa9142a8154a8955aab55e8bd56abd57aad55aa9550a8154a8d55a8b55e8b55e8bd56aad558a9540a8554aad55aaf55eab55e8bd56aad548a9540aa544aad55aaf45aaf55eab556aad54aa0540aa556aad55aaf55eab45eab556aa454aa0552a2556aad57a2f55aaf55eab556aa5542a0552a3556aad57a2f55a2f55a2b5562a5502a1552ab556abd57aad57a2f55aab5522a5502a8512ab556aad17aad15aa915aab152a81502a955aab556abd57aad17aad55aa9152a815428955a8b5568bd568ad558ad558a9550a8150a8d55aab55e8bd568bd168ad548a9140a81442a845aab456aa4568ac54aa8548a8540a8144aad55aab45eab4568a456aa4548a0540a215422d55a2b5562b4562a5542a4542a0540a0542a2d55a2f45a2b4520b4122a4500a0100a21142a815a2b1522a0522a1502a0502a0500a0116aad15a2915a2905208152280500805108a1540ad158a915029150a815028150280500815028ad1482d0482904009000280400800008a0540a8148a814028040a814028040280400800568a4148201482004000140200400004502a0540a4540a014020540a014020140200400014020a4100240002000000000200000000002a0500a0100a010020000a0100200002000000005208010000100000000010000000000150280500805008010000500801000010000000001000080000000000000000000000000000002804008000080000000008000000000000000000400000000000000000000000000000014020040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4396 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4396 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [1, 3, 4, 5, 6, 7, 8, 10]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [12, 14, 16, 17, 19, 21, 23, 25]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [28, 30, 32, 34, 36, 39, 41, 43]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [45, 47, 50, 52, 54, 56, 61, 63]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [65, 67, 72, 74, 76, 78, 81, 83]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [84, 85, 87, 92, 94, 96, 98, 101]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [103, 105, 107, 109, 112, 114, 116, 118]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [120, 121, 123, 124, 125, 127, 129, 131]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [132, 134, 136, 138, 140, 141, 142, 143]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [144, 145, 147, 149, 151, 153, 154, 156]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [158, 160, 161, 162, 164, 165, 167, 169]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [171, 173, 176, 178, 180, 182, 184, 187]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [189, 191, 193, 198, 200, 201, 202, 204]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [209, 211, 213, 215, 218, 220, 222, 224]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [229, 231, 233, 235, 240, 242, 244, 246]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [249, 251, 253, 255, 257, 260, 262, 264]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [266, 268, 269, 271, 273, 275, 277, 279]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [280, 281, 282, 284, 286, 288, 289, 290]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [291, 292, 293, 295, 297, 299, 301, 302]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [304, 306, 308, 309, 310, 313, 315, 317]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [319, 321, 324, 326, 328, 330, 332, 335]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [337, 339, 341, 346, 348, 349, 350, 352]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [357, 359, 361, 363, 366, 368, 369, 370]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [372, 377, 379, 381, 383, 386, 388, 389]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [390, 392, 394, 397, 399, 401, 403, 405]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [408, 409, 410, 412, 414, 416, 417, 419]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [421, 423, 425, 426, 427, 428, 429, 430]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [432, 434, 436, 437, 438, 439, 441, 443]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [445, 447, 449, 450, 452, 454, 456, 458]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [461, 463, 465, 467, 469, 472, 474, 476]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [478, 483, 485, 487, 489, 494, 496, 498]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [500, 503, 505, 507, 509, 514, 516, 517]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [518, 520, 525, 527, 529, 531, 534, 536]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [538, 540, 542, 545, 547, 549, 551, 553]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [554, 556, 557, 558, 560, 562, 564, 565]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [567, 569, 571, 573, 574, 575, 576, 577]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [578, 580, 582, 584, 586, 588, 589, 591]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [595, 597, 598, 600, 602, 604, 606, 609]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [611, 613, 615, 617, 620, 622, 624, 626]
theorem t38 : g38.all p=true := by decide
def g39 : List Nat := [628, 631, 633, 634, 635, 637, 642, 644]
theorem t39 : g39.all p=true := by decide
def g40 : List Nat := [646, 648, 651, 653, 654, 655, 657, 659]
theorem t40 : g40.all p=true := by decide
def g41 : List Nat := [662, 664, 666, 668, 670, 671, 673, 674]
theorem t41 : g41.all p=true := by decide
def g42 : List Nat := [675, 677, 679, 682, 684, 686, 688, 690]
theorem t42 : g42.all p=true := by decide
def g43 : List Nat := [693, 694, 695, 697, 699, 701, 702, 704]
theorem t43 : g43.all p=true := by decide
def g44 : List Nat := [706, 708, 710, 711, 712, 713, 714, 715]
theorem t44 : g44.all p=true := by decide
def g45 : List Nat := [717]
theorem t45 : g45.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38 ++ g39 ++ g40 ++ g41 ++ g42 ++ g43 ++ g44 ++ g45
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39,t40,t41,t42,t43,t44,t45]
#print axioms ok
end SevenProof.SerialCore130
