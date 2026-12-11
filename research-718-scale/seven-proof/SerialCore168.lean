import MaskPilot
namespace SevenProof.SerialCore168
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 570, 581, 590, 592, 594]
def d : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000040000000000000040080540000000000000000000000000000004000000000000000000200000000000000200402a0000000000000000000000000000002000100000000000000100201500000000100201502a1550000000001000000000000001002095000000000000080100a80000000080100a8150aa800000000080000000000000080104a880540000000040080540a85540040080544a8554aa955000040080540000000040082544aaf54000000200402a0542aa00000402a2542aa554aa8000200402a00000000200412a2557aaa15500100201502a1552aa55601512a3557aa554aa9550201502a15500100209512abd57aafd4000100a8150aa9552ab0020951aabd52aa554aa8100a8150aa80000104a8955eabd57eaa95580540a8554aa955aab55e8d55eabd57ea554aa8540a8554aa95580544aaf55eabf57eafd4080542aa554aad55aaf44aaf55eabf52aa5542a0542aa554aa80082557aaf55fabf57eaad57a1552aa554aad57aaf57aaf55fabf57ea5542a1552aa554aad57a3557aafd5fabf57eabd02a1552aa556abd57abd57aafd5fabf52aa150aa9552aa554aa812abd57eafd5fabf55eabd5ea9552aa556abd5fabd57eafd5fabf55e8554aa9552aa554abd5eabd57eafd5fabf55eaf54aa9552ab55eafd5eabf57eafd5faaf40a8554aa9552aa5542a05eabf57eafd5faaf57eaf55aa9552aa55eaf55fabf57eafd57aaf57aa554aa9552aa5542f55fabf57eafd57abf57aad54aa9552af57aaf55fabf57eafd57aa902aa554aa9552aa150aa95fabf57eabd57abd57aad54aa9550a817aafd5fabf57eabd558bd56aa554aa9550a8554afd5fabf55eabd5eabd56aa554aa9550bd56aafd5fabf55eabd5482002aa554aa8540a8554aa95faaf55eaa45eab556aa554aa85402057eafd5faaf55eaa45403552aa5542a0542aa554afd57aaf5562f55aab552aa5542a05403552aafd57aaf5522a41000002aa1502a0102aa554aa957aab1520801aa9552aa1502a01000057eabd57aa91520801001550a8150081552aa554abd558a91500d54aa9550a81500801001550aabd548a90400800000000a8040080002aa554aa8548a80400000aa8540a80400800000055eaa454820040000000054020040001552aa5542a45402004005542a054020040000000054022a410020000000000000020000000002aa1502a01002000000002a0100200000000000015208010000000000000010000000001550a8150080100000000150080100000000000000100008000000000000000000000000000000a804008000000000000008000000000000000000400000000000000000000000000000054020040000000000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4440 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4440 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [1, 3, 5, 6, 8, 10, 12, 14]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [16, 17, 19, 21, 23, 25, 27, 28]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [29, 30, 32, 34, 36, 37, 38, 39]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [40, 41, 43, 48, 50, 52, 54, 61]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [63, 65, 72, 74, 76, 83, 85, 87]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [94, 96, 98, 100, 105, 107, 109, 116]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [118, 120, 125, 127, 129, 131, 134, 136]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [138, 140, 142, 143, 145, 147, 149, 151]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [153, 154, 156, 158, 160, 162, 164, 165]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [167, 169, 171, 176, 178, 180, 185, 187]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [189, 191, 198, 200, 202, 209, 211, 213]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [220, 222, 224, 231, 233, 235, 237, 242]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [244, 246, 248, 253, 255, 257, 262, 264]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [266, 268, 269, 271, 273, 275, 277, 279]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [280, 282, 284, 286, 288, 290, 291, 293]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [295, 297, 299, 301, 302, 304, 306, 308]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [310, 312, 313, 315, 317, 319, 321, 323]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [324, 325, 326, 328, 333, 335, 337, 339]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [346, 348, 350, 357, 359, 361, 368, 370]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [372, 379, 381, 383, 385, 390, 392, 394]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [401, 403, 405, 410, 412, 414, 416, 419]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [421, 423, 425, 427, 428, 430, 432, 434]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [436, 438, 439, 441, 443, 445, 447, 449]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [450, 452, 454, 456, 461, 463, 465, 470]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [472, 474, 476, 481, 483, 485, 487, 494]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [496, 498, 505, 507, 509, 516, 518, 520]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [527, 529, 531, 533, 538, 540, 542, 544]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [546, 547, 549, 551, 552, 553, 554, 556]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [558, 560, 562, 564, 565, 567, 569, 571]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [573, 575, 576, 578, 580, 582, 584, 586]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [589, 591, 595, 597, 598, 600, 602, 604]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [606, 608, 609, 610, 611, 613, 615, 617]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [618, 619, 620, 622, 624, 626, 628, 630]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [631, 633, 635, 642, 644, 646, 653, 655]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [657, 664, 666, 668, 670, 675, 677, 679]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [681, 686, 688, 690, 695, 697, 699, 701]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [706, 708, 710, 712, 715, 717]
theorem t36 : g36.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36]
#print axioms ok
end SevenProof.SerialCore168
