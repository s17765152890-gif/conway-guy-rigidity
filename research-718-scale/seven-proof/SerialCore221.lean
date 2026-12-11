import MaskPilot
namespace SevenProof.SerialCore221
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 550, 570, 587, 590, 593]
def d : Nat := 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000001000000000100001000092000000000000000000000000000000100000000000000000000000000000000000010000000000000000000800000000080000800049000000004000040002480004000248082480124900000000004000000000400004000248000000000000000400000000040000400024800000002000020001240002000124041240092480100009202092004924209202492524924049250000100009200010000920209210492400001000010000920001000092000920049240080004901049002492104901249292492124928248092494924909249492594924b492494124b48082480124908248492494924b492494000248002480124900248012494124909249412404924a492484924a4924a4925a4924a4925a49652492d249652496d24b6d2496d24b2d20b692524925249252492d2492d2496d2492d20049240492404925049252492d249252492d249292496924929249692596924b692596925b492db4925b492db492db496db492db496da494d24b4924b4924b4925b4925b4925b4925a4901249412494924b4924b4925b4924b4925a4925a4925a4965a496da4b6da496da4b6d24b6d25b6d24b6d25b6d25b6d2db6925b692d3492d2492d2496d2496d2496d2496d2496924149250492d2492d2496d2496d2496d24969249692596925b692db692db696db492db496db496db496da496db4b6da4b6da4b6d24b4d24b4924b4925b4925b4925b4925a4925a49052494124b4925b4925b4925b4925b4925a4925a4965a4b6d24b6da5b6d25b6d25b6925b6d25b6925b692db492db692db492d3492d2492d2492d249692496d24969249692494924149240492d2496d2496d2496d249692496924969259492db496da496db496da496da496d2496da496d24b4d24b6924b4d24b4924a4924b4924a4925a492524925a49252490524901249012490025a4925b4925a4925a4925249252492524b6825a6925b4925b6925b492534925a49253492d249292492d24929249292490924929249012414924849241492400920049240092000920001492496924949249092084924009208096924149249692494d2494924849249492480920a492424924a49240490424920049040490000801249002480024800040002480004000040000124904248202480004000248000400005249012492524920248212490024820248000400924801241012400020001240002000020000000092000100001000000000100000000000000009200010000100000000010000000000492400920809200010000920001000010000000049000080000800000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000024800040000400000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4551 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4551 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [1, 2, 4, 7, 10, 13, 16, 18]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [19, 21, 22, 24, 27, 30, 33, 35]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [36, 38, 39, 41, 42, 44, 47, 50]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [53, 56, 58, 59, 61, 64, 67, 70]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [73, 75, 76, 78, 79, 81, 84, 87]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [90, 93, 95, 96, 98, 99, 101, 104]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [107, 110, 112, 113, 115, 116, 118, 119]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [121, 124, 126, 127, 130, 132, 133, 135]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [136, 138, 139, 141, 144, 146, 147, 149]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [150, 152, 153, 155, 156, 158, 159, 161]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [164, 166, 167, 169, 170, 172, 173, 175]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [176, 178, 181, 184, 186, 187, 189, 190]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [192, 193, 195, 196, 198, 201, 204, 206]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [207, 209, 210, 212, 213, 215, 216, 218]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [221, 224, 226, 227, 229, 230, 232, 233]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [235, 236, 238, 241, 243, 244, 246, 247]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [249, 250, 252, 253, 255, 256, 258, 261]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [263, 264, 266, 267, 269, 270, 272, 273]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [274, 275, 276, 278, 280, 281, 283, 284]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [286, 287, 289, 290, 292, 294, 295, 296]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [297, 298, 300, 301, 303, 304, 306, 307]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [309, 312, 314, 315, 317, 318, 320, 321]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [323, 324, 326, 329, 332, 334, 335, 337]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [338, 340, 341, 343, 344, 346, 349, 352]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [354, 355, 357, 358, 360, 361, 363, 364]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [366, 369, 372, 374, 375, 377, 378, 380]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [381, 383, 384, 386, 389, 392, 394, 395]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [397, 398, 400, 401, 403, 404, 406, 409]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [411, 412, 414, 415, 417, 418, 420, 421]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [423, 424, 426, 429, 431, 432, 434, 435]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [437, 438, 440, 443, 444, 446, 449, 451]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [452, 454, 455, 457, 460, 463, 466, 468]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [469, 471, 472, 474, 475, 477, 480, 483]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [486, 489, 491, 492, 494, 497, 500, 503]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [506, 508, 509, 511, 512, 514, 517, 520]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [523, 526, 528, 529, 531, 532, 534, 537]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [540, 543, 545, 546, 548, 549, 551, 552]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [554, 557, 560, 563, 566, 568, 569, 571]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [572, 574, 577, 580, 583, 585, 586, 588]
theorem t38 : g38.all p=true := by decide
def g39 : List Nat := [589, 591, 597, 600, 603, 605, 606, 608]
theorem t39 : g39.all p=true := by decide
def g40 : List Nat := [609, 611, 614, 617, 620, 622, 623, 625]
theorem t40 : g40.all p=true := by decide
def g41 : List Nat := [626, 628, 629, 631, 634, 637, 640, 643]
theorem t41 : g41.all p=true := by decide
def g42 : List Nat := [645, 646, 648, 649, 651, 654, 657, 660]
theorem t42 : g42.all p=true := by decide
def g43 : List Nat := [662, 663, 665, 666, 668, 669, 671, 674]
theorem t43 : g43.all p=true := by decide
def g44 : List Nat := [676, 677, 680, 682, 683, 685, 686, 688]
theorem t44 : g44.all p=true := by decide
def g45 : List Nat := [689, 691, 694, 696, 697, 699, 700, 702]
theorem t45 : g45.all p=true := by decide
def g46 : List Nat := [703, 705, 706, 708, 709, 711, 714, 716]
theorem t46 : g46.all p=true := by decide
def g47 : List Nat := [717]
theorem t47 : g47.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38 ++ g39 ++ g40 ++ g41 ++ g42 ++ g43 ++ g44 ++ g45 ++ g46 ++ g47
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39,t40,t41,t42,t43,t44,t45,t46,t47]
#print axioms ok
end SevenProof.SerialCore221
