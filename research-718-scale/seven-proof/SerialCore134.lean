import MaskPilot
namespace SevenProof.SerialCore134
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 570, 581, 592, 594]
def d : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000040000000004000040080140000000000000000000000000000004000000000000000000200000000020000200400a0000000000000000000000000000002000100000000010000100201500010020150200500a0150000000001000000000100001002085000000008000080100a800080100a8100280500a8000000000800000000080004801042880540004008054080540a855480540a8154280540a8050000400805400040082540821442aa540200402a0402a0542aa400a0540aa1402a054028000200402a001200412a2415a21552aa155201502a1552a1552aa556a0550aa1552a054028150201502a955209512aad50aa9552aa94028150aa9502a9552ab502a8550aa9502a0140a8100a8154aa905689556aad55ea9554aa955a8554aa955aa955aab556a8554aa9554a0540a8554aa554aab55a8b556aaf54aab554aad40aa554aad54aad55aab542aa554aaa500a0542aa550aa555aab45fab557aaf55eaa556aad57aa556aad55aad55aab557aa5552aa556a1552aa556aad55aafd5aabd57aaf552ab556abd52ab556aad56aad55aabd52aad552aa502a9552aa556aad55eabd5fabd57aab556ab55eabd56ab556aad57ead55eabd57aa9552ab55ea9552ab556aaf55eafd5eabd55aab55aaf55eab55aab556abf56aaf55eabd54aa9552aa54aa9552aa557aaf55eaad5faad55aab55aaf55eab55aab557aaf57eaf55eaad55aa9552af55aa9552abd57aaf556afd56aad55aad57aaf55aad55aabd57abf57aaf556aad54aa9552a814aa9556aa957aab556aad56aad55aa957aad55aa955eabd57aab57eab556aad54aa9550ad54aa9554abd55aab556ab556aad54abd56aad54aaf55eabd55abf45aab554aa154aa8540a014aaa554aa855aab556aa556aa554aa056aa555aaa55eaad55a2b55aaa554aa5542a0540a5552aa5542ad55aab552ab552aa5542b552aa5552af556aad5522d412aa5502a0102a0500a8152aa1542a815aa9552a8152aa15028052aa9552aa156aa915209552a815008150280540a9550aa1540ad54aa9550a9550a815009550aa95508b5048a904009000a804008000280540a8050aa0540a004aa8540a8040a804008054aa8450820548200400054020040001402a0540285502a054025542a0540205402004000540228410024000200000000020000000002a0140280102a010020002a0100200002000000014208010000100000000010000000001500a0140081500801000150080100001000000000100008000000000000000000000000000000a004008000080000000008000000000000000000400000000000000000000000000000050020040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4400 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4400 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [1, 3, 4, 6, 8, 10, 12, 14]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [15, 17, 19, 21, 23, 25, 26, 28]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [30, 32, 34, 36, 37, 39, 41, 43]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [45, 50, 52, 54, 56, 61, 63, 65]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [67, 72, 74, 76, 78, 80, 83, 85]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [87, 94, 96, 98, 100, 103, 105, 107]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [109, 111, 114, 116, 118, 120, 122, 125]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [127, 129, 131, 134, 136, 138, 140, 145]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [147, 149, 151, 156, 158, 160, 162, 165]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [167, 169, 171, 174, 176, 178, 180, 182]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [185, 187, 189, 191, 193, 198, 200, 202]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [204, 209, 211, 213, 220, 222, 224, 229]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [231, 233, 235, 240, 242, 244, 246, 248]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [251, 253, 255, 257, 259, 262, 264, 266]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [268, 270, 271, 273, 275, 277, 279, 281]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [282, 284, 286, 288, 293, 295, 297, 299]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [302, 304, 306, 308, 310, 311, 313, 315]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [317, 319, 321, 322, 324, 326, 328, 330]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [335, 337, 339, 341, 346, 348, 350, 352]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [357, 359, 361, 363, 365, 368, 370, 372]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [379, 381, 383, 385, 388, 390, 392, 394]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [396, 399, 401, 403, 405, 407, 410, 412]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [414, 416, 419, 421, 423, 425, 430, 432]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [434, 436, 441, 443, 445, 447, 450, 452]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [454, 456, 459, 461, 463, 465, 467, 470]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [472, 474, 476, 478, 483, 485, 487, 489]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [494, 496, 498, 505, 507, 509, 514, 516]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [518, 520, 525, 527, 529, 531, 533, 536]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [538, 540, 542, 544, 547, 549, 551, 553]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [555, 556, 558, 560, 562, 564, 566, 567]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [569, 571, 573, 575, 577, 578, 580, 582]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [584, 586, 588, 589, 591, 595, 596, 598]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [600, 602, 604, 606, 607, 609, 611, 613]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [615, 617, 620, 622, 624, 626, 628, 630]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [631, 633, 635, 637, 642, 644, 646, 648]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [650, 653, 655, 657, 659, 661, 664, 666]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [668, 670, 672, 675, 677, 679, 681, 684]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [686, 688, 690, 692, 695, 697, 699, 701]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [703, 706, 708, 710, 712, 714, 715, 717]
theorem t38 : g38.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38]
#print axioms ok
end SevenProof.SerialCore134
