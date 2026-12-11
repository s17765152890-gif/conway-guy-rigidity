import MaskPilot
namespace SevenProof.SerialCore137
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 570, 587, 590, 593]
def d : Nat := 0x40000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000001000000000100001000092000000000000000000000000000000100000000000000000008000000000800008000490000000000000000000000000000000800040000000004000040002480004000248002480124900000000004000000000400004000248000000020000200012400020001240412400924800000000020000000002000120001240092000100009200092004924009202492504924049250000100009200010000920009200492400800049010490024921049012492924920249280000800049000480004900249002492124900248092490124909249492494924b492494124b48002480124900248012494124909249412404924a492484924a4924a4925a4924a0925a400124009248092400924a492484924a49242492524925249252492d2492d2496d2492d20969240492404925049252492d249252492d249292496924929249692496924b692496904b49202492024929249292496924929249692494924b4924b4924b4925b4925b4925b4925a4905249412494924b4924b4925b4924b4925a4925a4925a4925a492da492da492da492d2482924a0924a4925a4925a492da4925a492d2492d2492d2496d2496d2496d2496d2496924149250492d2492d2496d2496d2496d24969249692496924b6924b6924b6924b4924b4920a4928249692496924b6924b6924b6924b4924b4924b4925b4925b4925b4925a4925a49052494124b4925b4925b4925b4925b4925a4925a4925a492d2492da492d2492d249292482924a0925a492da492da492da492d2492d2492d2492d249692496d24969249692494924149250492d2496d2496d2496d2496924969249692494924b4924a4924b4924a4924a4920249202496904b4924b6924b4924b4924a4924b4924a4925a492524925a492524905249012490124b4825a4925b4925a4925a4925249252492524921249292490924929248012480924801240012d248292492d2492924929249092492924901241492484924149240092004924009200096924149249692494924949248492404924809200492424920049200490000900049000080000a492024924a4924049042492004904049000080124900248002480004000248000400005249012490524920248012490024800248000400024801240002400020000000002000000000092480124101240002000124000200002000000009200010000100000000010000000000492400920009200010000920001000010000000001000080000000000000000000000000000004900008000080000000008000000000000000000400000000000000000000000000000024800040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4403 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4403 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [1, 2, 4, 5, 7, 9, 10, 11]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [12, 13, 15, 16, 18, 19, 21, 22]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [24, 27, 29, 30, 32, 33, 35, 36]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [38, 39, 41, 42, 44, 47, 49, 50]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [52, 53, 55, 56, 58, 59, 61, 64]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [67, 69, 70, 72, 73, 75, 76, 78]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [79, 81, 84, 87, 89, 90, 92, 93]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [95, 96, 98, 99, 101, 104, 107, 109]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [110, 112, 113, 115, 116, 118, 119, 121]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [124, 126, 127, 129, 130, 132, 133, 135]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [136, 138, 139, 141, 144, 146, 147, 149]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [150, 152, 153, 155, 156, 158, 159, 161]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [164, 166, 167, 169, 170, 172, 173, 175]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [176, 178, 181, 184, 186, 187, 189, 190]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [192, 193, 195, 196, 198, 201, 204, 206]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [207, 209, 210, 212, 213, 215, 216, 218]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [221, 224, 226, 227, 229, 230, 232, 233]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [235, 236, 238, 241, 243, 244, 246, 247]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [249, 250, 252, 253, 255, 256, 258, 261]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [263, 264, 266, 267, 269, 270, 272, 273]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [274, 275, 276, 278, 280, 281, 283, 284]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [286, 287, 289, 290, 292, 294, 295, 296]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [297, 298, 300, 301, 303, 304, 306, 307]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [309, 312, 314, 315, 317, 318, 320, 321]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [323, 324, 326, 329, 332, 334, 335, 337]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [338, 340, 341, 343, 344, 346, 349, 352]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [354, 355, 357, 358, 360, 361, 363, 364]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [366, 369, 372, 374, 375, 377, 378, 380]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [381, 383, 384, 386, 389, 392, 394, 395]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [397, 398, 400, 401, 403, 404, 406, 409]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [411, 412, 414, 415, 417, 418, 420, 421]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [423, 424, 426, 429, 431, 432, 434, 435]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [437, 438, 440, 441, 443, 444, 446, 449]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [451, 452, 454, 455, 457, 458, 460, 461]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [463, 466, 468, 469, 471, 472, 474, 475]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [477, 478, 480, 481, 483, 486, 489, 491]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [492, 494, 495, 497, 498, 500, 501, 503]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [506, 508, 509, 511, 512, 514, 515, 517]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [518, 520, 521, 523, 526, 528, 529, 531]
theorem t38 : g38.all p=true := by decide
def g39 : List Nat := [532, 534, 535, 537, 538, 540, 541, 543]
theorem t39 : g39.all p=true := by decide
def g40 : List Nat := [545, 546, 548, 549, 551, 552, 554, 555]
theorem t40 : g40.all p=true := by decide
def g41 : List Nat := [557, 558, 559, 560, 561, 563, 565, 566]
theorem t41 : g41.all p=true := by decide
def g42 : List Nat := [568, 569, 571, 572, 574, 575, 577, 579]
theorem t42 : g42.all p=true := by decide
def g43 : List Nat := [580, 582, 583, 585, 586, 588, 589, 591]
theorem t43 : g43.all p=true := by decide
def g44 : List Nat := [597, 599, 600, 602, 603, 605, 606, 608]
theorem t44 : g44.all p=true := by decide
def g45 : List Nat := [609, 611, 614, 617, 619, 620, 622, 623]
theorem t45 : g45.all p=true := by decide
def g46 : List Nat := [625, 626, 628, 629, 631, 634, 637, 639]
theorem t46 : g46.all p=true := by decide
def g47 : List Nat := [640, 642, 643, 645, 646, 648, 649, 651]
theorem t47 : g47.all p=true := by decide
def g48 : List Nat := [654, 657, 659, 660, 662, 663, 665, 666]
theorem t48 : g48.all p=true := by decide
def g49 : List Nat := [668, 669, 671, 674, 676, 677, 679, 680]
theorem t49 : g49.all p=true := by decide
def g50 : List Nat := [682, 683, 685, 686, 688, 689, 691, 694]
theorem t50 : g50.all p=true := by decide
def g51 : List Nat := [696, 697, 699, 700, 702, 703, 705, 706]
theorem t51 : g51.all p=true := by decide
def g52 : List Nat := [708, 709, 711, 714, 716, 717]
theorem t52 : g52.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38 ++ g39 ++ g40 ++ g41 ++ g42 ++ g43 ++ g44 ++ g45 ++ g46 ++ g47 ++ g48 ++ g49 ++ g50 ++ g51 ++ g52
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39,t40,t41,t42,t43,t44,t45,t46,t47,t48,t49,t50,t51,t52]
#print axioms ok
end SevenProof.SerialCore137
