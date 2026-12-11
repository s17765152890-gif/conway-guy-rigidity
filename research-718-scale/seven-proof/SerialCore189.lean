import MaskPilot
namespace SevenProof.SerialCore189
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 550, 570, 581, 590, 592, 594]
def d : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000004000040080540000000000000000000000000000004000000000000000000000000000020000200402a0000000000000000000000000000002000000000000000000000001000010020150201502a15500000000000000000001000010020150000000000000000008000080100a8100a8150aa800000000000000000008000080100a8000000000000000004008054080540a8554a8554aa955000000000400004008054080540a855400000000000200402a0402a0542aa542aa554aa80000000020000200402a0402a0542aa00000000000100201502a1552a1552ab556aa554aa95500010020150201502a1552a1552aa55400000080100a8150aa950aa955aab552aa554aa800080100a8100a8150aa950aa9552aa00000040080540a8554aad55aad55aab556aa554aa854080540a8554a8554aad55aa9552aa554000402a0542aa556aad54aad55aab552aa5542a0402a0542aa542aa556aad54aa9552aa000201502a1552ab556aad57aad55aab552aa5542a1502a1552ab556ab556aad55aa9552aa15020150aa9552ab556abd56aad55aa9552aa150a8150aa955aab552ab556aad54aa9550a8100a8554aa955aab55eabd56aad55aa9550a8550a8554aad55aab55eab556aad54aa9550a8540a8554aad55aaf55eab556aad54aa8540a8542aa554aad55aab55aab556aa554aa8542a0542aa556aad55aaf55eab556aa5542a0542a1552aa556aad55aaf55aab556aa5542a1542a1552ab556aad57aaf55aab552aa5542a0102a1552aa556aad55aa955aab552aa1502a150aa9552ab556aad57aad55aa9552aa15008150aa9552ab556aad55aad55aa9550a8150a8554aa955aab556abd56aad55aa9550a815008000aa9552aa556aad54aa854aa8540a8040a8554aa955aab556aa556aad54aa8540a804000554aa9552ab556aa5542a5542a054020542aa554aad55aab556ab556aa5542a05402004000000aa9552aa152aa1502a0102a010020002aa554aa955aab552aa152aa1502a01002000000554aa9550a9550a81500815008010001552aa554aad55aa9550a9550a81500801000000000000aa8540a8040a80400800008000000002aa554aa854aa8540a8040a804008000000000005542a054020540200400004000000001552aa5542a5542a0540205402004000000000000000002a010020000200000000000000000002aa1502a0102a01002000020000000000000000015008010000100000000000000000001550a8150081500801000010000000000000000000000008000000000000000000000000000000a804008000080000000000000000000000000000400000000000000000000000000000054020040000400000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4480 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4480 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [1, 3, 6, 8, 10, 12, 14, 17]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [19, 21, 23, 25, 28, 30, 32, 34]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [36, 37, 39, 41, 43, 45, 47, 48]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [50, 52, 54, 56, 58, 59, 60, 61]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [63, 65, 67, 68, 69, 70, 72, 74]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [76, 77, 78, 79, 80, 81, 83, 85]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [87, 88, 89, 90, 92, 94, 96, 98]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [100, 101, 103, 105, 107, 109, 112, 114]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [116, 118, 120, 123, 125, 127, 129, 131]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [134, 136, 138, 140, 145, 147, 149, 151]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [156, 158, 160, 162, 165, 167, 169, 171]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [173, 176, 178, 180, 182, 184, 185, 187]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [189, 191, 193, 195, 196, 197, 198, 200]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [202, 204, 205, 206, 207, 208, 209, 211]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [213, 215, 216, 217, 218, 220, 222, 224]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [225, 226, 227, 229, 231, 233, 235, 237]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [238, 240, 242, 244, 246, 248, 249, 251]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [253, 255, 257, 260, 262, 264, 266, 268]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [271, 273, 275, 277, 279, 282, 284, 286]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [288, 293, 295, 297, 299, 302, 304, 306]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [308, 310, 313, 315, 317, 319, 321, 324]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [326, 328, 330, 332, 333, 335, 337, 339]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [341, 343, 344, 345, 346, 348, 350, 352]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [353, 354, 355, 357, 359, 361, 363, 364]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [365, 366, 368, 370, 372, 373, 374, 375]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [377, 379, 381, 383, 385, 386, 388, 390]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [392, 394, 397, 399, 401, 403, 405, 408]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [410, 412, 414, 416, 419, 421, 423, 425]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [430, 432, 434, 436, 441, 443, 445, 447]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [450, 452, 454, 456, 458, 461, 463, 465]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [467, 469, 470, 472, 474, 476, 478, 480]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [481, 483, 485, 487, 489, 491, 492, 493]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [494, 496, 498, 500, 501, 502, 503, 504]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [505, 506, 507, 509, 511, 512, 513, 514]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [516, 518, 520, 521, 522, 523, 525, 527]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [529, 531, 533, 534, 536, 538, 540, 542]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [544, 545, 547, 549, 551, 553, 556, 558]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [560, 562, 564, 567, 569, 571, 573, 575]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [578, 580, 582, 584, 586, 589, 591, 595]
theorem t38 : g38.all p=true := by decide
def g39 : List Nat := [598, 600, 602, 604, 606, 609, 611, 613]
theorem t39 : g39.all p=true := by decide
def g40 : List Nat := [615, 617, 618, 620, 622, 624, 626, 628]
theorem t40 : g40.all p=true := by decide
def g41 : List Nat := [629, 630, 631, 633, 635, 637, 638, 639]
theorem t41 : g41.all p=true := by decide
def g42 : List Nat := [640, 641, 642, 644, 646, 648, 649, 650]
theorem t42 : g42.all p=true := by decide
def g43 : List Nat := [651, 653, 655, 657, 658, 659, 660, 662]
theorem t43 : g43.all p=true := by decide
def g44 : List Nat := [664, 666, 668, 670, 671, 673, 675, 677]
theorem t44 : g44.all p=true := by decide
def g45 : List Nat := [679, 681, 682, 684, 686, 688, 690, 693]
theorem t45 : g45.all p=true := by decide
def g46 : List Nat := [695, 697, 699, 701, 704, 706, 708, 710]
theorem t46 : g46.all p=true := by decide
def g47 : List Nat := [712, 715, 717]
theorem t47 : g47.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38 ++ g39 ++ g40 ++ g41 ++ g42 ++ g43 ++ g44 ++ g45 ++ g46 ++ g47
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39,t40,t41,t42,t43,t44,t45,t46,t47]
#print axioms ok
end SevenProof.SerialCore189
