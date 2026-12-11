import MaskPilot
namespace SevenProof.SerialCore153
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 581, 590, 592, 594]
def d : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000040000000004000040080540000000000000000000000000000004000000000000000000200000000020000000402a0000000000000000000000000000002000100000000010000100201500010020150201502a1550000000001000000000100001002095000000008000000100a800000100a810020150aa800000000080000000008000400104a880540004008054080540a855480540a8554a8554aa955000040080540004008254080544aaf540000402a040080542aa40080542aa540a8554aa8000000402a001000412a201582557aaa155201502a1552a1552ab556a1552aa557aa554aa9550201502a955201512abd52a3557aafd4020150aa9502a155aab502a1552abd52aa554aa800020154aa80560955eaa857ebd57eaad55a8554aa955aad55aab55ea955eabd57ea554aa8554a8554aaf55a8d55eabf5eabd57eafd40a8554aad54aad55aaf54aad55eabf52aa5542aa000aa557aaa15faf55faaa5febf57eaad57aa556aad57aad57aaf55faf55fabf57ea5552aa556ab557aafd7aaf55faff5fabf57eabd52ab556abd56abd57aafd6aaf55fabf52aa1552aa012abd57eaa97fafd5faab5febf55eabd56ab55eabd57ebd57eafd7fafd5fabf55ea9552ab55eabd57ebfd7eafd5faff5fabf55eab55aaf55eabf5eabd57ebfd6aafd5faaf40aa9552aa05eabf57eaad7fafd57aaf5faaf55eab55aaf55fabf5febf57eafd7fafd57aaf55aa9552af55fabf57ebfd7eafd57afd57aaf55aad57aaf55faff5aabf57ebfd2aafd57aa900aa9550aa95fabf55eaad7eabd57aad57aad55aa957aafd5fabf5febf55eabd7eabd55aad54aa9554afd5fabf55ebf55eabd56abd56aad54abd56aafd5faff4aabf55ebf50aabd54aa000aa8554aa95faaf556aa55eab556aa556aa5542a057eafd57aaf5faaf5562b55eaa5542a5542aa554afd57aaf552af55aab556ab552aa5542b556aafd57afd42aaf5520d402aa550080002aa554aa957aa9550a815aab550a8152aa15008057eabd558a957aa915009552a8150081552aa554abd54aa9550ad55aa9550a9550a815009550aabd54835008a904001000a8040000002aa5542a054aa85402004aa854020040a804000055eaa454020548200400054020040001552aa5542a5542a054025542a054020540200400054022a410004000200000000020000000002aa150080102a010000002a0100000002000000015208010000100000000010000000001550a8150081500801000150080100001000000000100008000000000000000000000000000000a804000000080000000008000000000000000000400000000000000000000000000000054020040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4420 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4420 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [1, 3, 5, 6, 8, 10, 12, 14]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [16, 17, 18, 19, 20, 21, 23, 28]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [30, 32, 34, 41, 43, 45, 52, 54]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [56, 58, 60, 63, 65, 74, 76, 83]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [85, 87, 89, 94, 96, 98, 100, 105]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [107, 114, 116, 118, 120, 125, 127, 129]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [131, 136, 138, 140, 142, 145, 147, 149]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [151, 154, 156, 158, 160, 165, 167, 169]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [171, 178, 180, 182, 189, 191, 200, 202]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [209, 211, 213, 220, 222, 224, 231, 233]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [242, 244, 251, 253, 255, 257, 262, 264]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [266, 268, 273, 275, 277, 279, 282, 284]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [286, 288, 290, 291, 293, 295, 297, 299]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [301, 302, 304, 306, 308, 313, 315, 317]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [319, 326, 328, 330, 337, 339, 341, 348]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [350, 359, 361, 368, 370, 372, 379, 381]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [383, 385, 390, 392, 399, 401, 403, 405]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [410, 412, 414, 416, 421, 423, 425, 427]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [430, 432, 434, 436, 439, 441, 443, 445]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [450, 452, 454, 456, 461, 463, 465, 467]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [474, 476, 485, 487, 490, 492, 494, 496]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [498, 505, 507, 509, 516, 518, 527, 529]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [530, 532, 534, 536, 538, 540, 547, 549]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [551, 553, 558, 560, 562, 564, 566, 567]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [569, 571, 572, 573, 574, 575, 576, 578]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [580, 582, 584, 586, 589, 591, 595, 597]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [598, 599, 600, 602, 604, 606, 608, 610]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [611, 613, 615, 622, 624, 626, 633, 635]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [637, 639, 644, 646, 648, 650, 652, 655]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [657, 664, 666, 668, 670, 675, 677, 679]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [681, 686, 688, 690, 692, 695, 697, 699]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [701, 706, 708, 710, 712, 715, 717]
theorem t31 : g31.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31]
#print axioms ok
end SevenProof.SerialCore153
