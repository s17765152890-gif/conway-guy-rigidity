import MaskPilot
namespace SevenProof.SerialCore132
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 570, 581, 590, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000400000000040000400804400000000000000000000000000000040000000000000000002000000000200002004022000000000000000000000000000000200010000000001000010020110001002011020150221110000000001000000000100001002091000000008000080100880008010088100a811088800000000080000000008000480104888044000400804408054088444805408854488554888440000400804400040082440825448a644020040220402a044222402a0442a2442aa444220000200402200120041222413a2457222111201502215122155223512215522355322554220110201502291120951229d122bd532a9900a8110a8910aa911a8910aa951aa9912aa110088100a811488904e8915e8995ee9955c88d448855488d5488d5588d54e8d55c89d54c81540885448a5548af448af54caf74cabf54ea2442aa546aa446aad46aa744aaf54eaa640aa0442a2452aa457a2657ba657fa675faa755623552a355623557a3557a2757ba7557227512215522b5522bd572bdd32bfd73afd53aaf51aa9512ab55aabd12abd53abdd32afd53a8910aa915aa915eab95fe99d7eb9d7fa9d57a8d55a8955aad55e89d5ee9d5fe99d7ea9d5588d5488d558af55caff5cebf5ccbfd5eabd44aad54aad548af55eaf74caff5cebf54eabd46aa444aac57aae55fae75fea65deaf55ea2556aa556aa457aaf57fa675fae75fea755ea355622556235572afd732ff572ef5722f556ab5522b5562bd572bfd73afd732ff53aaf512ab512aa1122b957ea9977ab957aa917aab55aa9152ab15eab957eb9d7fa9977a9d57a8955a895508915c89d55cbbd5c8bd558bd5588d558a95588d55cabf5ccbfd4cbbd4c8bd44aa9448a8440aa04caae55eaa45caac56aac44aac54aa8448ae55faa65dea655ea245ea2554a2454220550265572275562e556235562255622554224562275532ef5322f5122e412225102a010220110aa9132ab152aa1122b112aa1122a1102a0132a9957a8917289152091128815008110088554899558895508915889550891508815009110889d448b904889040090008804008000088444aa8448a8440a804888440a80408804008044ca245482044820040004402004000044222554224542205402444220540204402004000440222410024000200000000020000000002221102a0102201002000220100200002000000011208010000100000000010000000001110881500811008010001100801000010000000001000080000000000000000000000000000008804008000080000000008000000000000000000400000000000000000000000000000044020040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4398 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4398 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [1, 2, 3, 5, 6, 8, 10, 12]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [14, 17, 18, 19, 21, 23, 28, 30]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [32, 34, 38, 39, 41, 43, 45, 52]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [54, 58, 59, 63, 65, 74, 76, 78]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [79, 82, 83, 85, 89, 94, 96, 98]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [103, 105, 107, 109, 114, 116, 118, 119]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [120, 122, 123, 125, 127, 129, 131, 134]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [136, 138, 140, 142, 143, 145, 147, 149]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [151, 154, 156, 158, 160, 162, 163, 165]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [166, 167, 169, 171, 176, 178, 180, 182]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [187, 189, 191, 200, 202, 203, 206, 207]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [211, 213, 220, 222, 226, 227, 231, 233]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [242, 244, 246, 247, 251, 253, 255, 257]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [262, 264, 266, 267, 268, 271, 273, 275]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [277, 279, 282, 283, 284, 286, 287, 288]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [290, 291, 293, 295, 297, 299, 302, 303]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [304, 306, 307, 308, 311, 313, 315, 317]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [319, 323, 324, 326, 328, 330, 337, 339]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [343, 344, 347, 348, 350, 359, 361, 363]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [367, 368, 370, 374, 379, 381, 383, 387]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [388, 390, 391, 392, 394, 399, 401, 403]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [405, 407, 410, 412, 414, 416, 419, 421]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [423, 425, 427, 428, 430, 431, 432, 434]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [436, 439, 441, 443, 445, 447, 450, 451]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [452, 454, 456, 461, 463, 465, 467, 471]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [472, 474, 476, 485, 487, 491, 492, 496]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [498, 505, 507, 511, 512, 515, 516, 518]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [527, 529, 531, 532, 536, 538, 540, 542]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [547, 549, 551, 552, 553, 555, 556, 558]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [560, 562, 564, 567, 569, 571, 572, 573]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [575, 576, 578, 580, 582, 584, 586, 588]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [589, 591, 595, 596, 598, 599, 600, 602]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [604, 608, 609, 611, 613, 615, 622, 624]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [626, 628, 629, 632, 633, 635, 639, 644]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [646, 648, 652, 653, 655, 657, 659, 664]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [666, 668, 670, 672, 673, 675, 676, 677]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [679, 684, 686, 688, 690, 692, 695, 697]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [699, 701, 704, 706, 708, 710, 712, 713]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [715, 716, 717]
theorem t38 : g38.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38]
#print axioms ok
end SevenProof.SerialCore132
