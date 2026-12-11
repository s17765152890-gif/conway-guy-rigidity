import MaskPilot
namespace SevenProof.SerialCore301
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 550, 570, 581, 590, 592, 594]
def d : Nat := 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000100001002015000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000040000000004000040080540004008054080540a8554000000000400000000040000400805400000000000000000000000000000040000000000000000000000000000000010000100201500010020150201502a155201502a1552a1552aa554000100201500010020150201502a15500000000010000000001000010020150000000000000000000000400004008054080540a855480540a8554a8554aad55a8554aad55ea9552aa554080540a855480540a8554a8554aa955000040080540004008054080540a855400000000000000010020150201502a1552a1552ab556a1552ab556ab556abd57aa557aaf55fa9552aa1552a1552ab556a1552ab557aa554aa9550201502a155201502a1552a1552aa554000000000040080540a8554a8554aad55aad55aaf55ea955aaf55eab55eabd57ebd57eafd5fa9554aad55aad55aaf55ea955eabd57ea554aa8554a8554aad55a8554aad55aa9552aa5540000000201502a1552ab556aa556abd57aad57aaf55aad57aaf55faf55fabf57ebf57eafd57aa556abd57aad57aaf55faf55fabf57ea5552ab556ab556abd57aa556aad55aa9552aa1500000100a8554aa955aab556ab55eabd56abd57aad54abd57eafd5fafd5fabf55ebf55eabd56ab55eabd57ebd57eafd5fafd5fabf55ea955aaf55eab55eabd56ab556aad54aa9550a80400000542aa554aad55aab552af55eab556ab556aa5552bf57eafd57afd57aaf55aaf55eab552af55fabf57ebf57eafd57afd57aaf55aad57aaf55aaf55eab552ab556aa5542a0540200000001552aa554aad55aa9550ad55aa9550a9550aa9552bf55eabd54abd57aad55aad55aa9554afd5fabf55ebf55eabd56abd57aad54abd57aad55aad55aa9550a9550a8150080100000000001552aa5542a5542a054025542a054020554aa9552af556aa5542b556aa5542a5542aa554afd57aaf552af55eab556ab556aa5542b556aa5542a5542a05402054020040000000000000001550a815008150080100015008010000554aa9550a9550a815009550a8150081552aa554abd55aa9550ad55aa9550a9550a815009550a815008150080100001000000000000000000000054020040000400000000040000000005542a054020540200400054020040001552aa5542a5542a054025542a054020540200400054020040000400000000000000000000000000000000100000000000000000000000000000015008010000100000000010000000001550a81500815008010001500801000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000054020040000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4705 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4705 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [1, 3, 6, 8, 10, 12, 17, 19]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [21, 23, 28, 30, 32, 34, 41, 43]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [48, 50, 52, 54, 61, 63, 65, 72]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [74, 76, 83, 85, 92, 94, 96, 103]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [105, 107, 114, 116, 118, 120, 125, 127]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [129, 131, 132, 134, 136, 138, 140, 143]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [145, 147, 149, 154, 156, 158, 160, 165]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [167, 169, 171, 174, 176, 178, 180, 185]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [187, 189, 191, 196, 198, 200, 202, 205]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [207, 209, 211, 214, 216, 218, 220, 222]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [225, 227, 229, 231, 233, 236, 238, 240]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [242, 244, 245, 247, 249, 251, 253, 255]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [256, 258, 260, 262, 264, 266, 267, 268]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [269, 271, 273, 275, 276, 277, 278, 279]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [280, 281, 282, 284, 286, 287, 288, 289]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [290, 291, 292, 293, 294, 295, 296, 297]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [298, 299, 300, 301, 302, 303, 304, 305]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [306, 308, 310, 312, 313, 314, 315, 317]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [319, 321, 323, 325, 326, 328, 330, 332]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [334, 336, 337, 339, 341, 343, 345, 348]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [350, 352, 354, 356, 359, 361, 363, 365]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [367, 370, 372, 374, 376, 378, 379, 381]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [383, 385, 390, 392, 394, 396, 401, 403]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [405, 407, 410, 412, 414, 416, 418, 421]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [423, 425, 427, 430, 432, 434, 436, 438]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [441, 443, 445, 447, 449, 450, 452, 454]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [456, 458, 460, 462, 463, 465, 467, 474]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [476, 478, 485, 487, 489, 496, 498, 500]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [502, 507, 509, 516, 518, 520, 522, 527]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [529, 531, 533, 538, 540, 542, 544, 547]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [549, 551, 553, 558, 560, 562, 564, 569]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [571, 573, 575, 578, 580, 582, 584, 586]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [589, 591, 598, 600, 602, 604, 611, 613]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [615, 622, 624, 626, 633, 635, 642, 644]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [646, 653, 655, 657, 664, 666, 668, 670]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [675, 677, 684, 686, 688, 690, 695, 697]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [699, 701, 706, 708, 710, 712, 715, 717]
theorem t36 : g36.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36]
#print axioms ok
end SevenProof.SerialCore301
