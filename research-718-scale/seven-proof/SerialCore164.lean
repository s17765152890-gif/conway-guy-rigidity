import MaskPilot
namespace SevenProof.SerialCore164
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 570, 581, 587, 592, 593]
def d : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000040000000000000040082180000000000000000000000000000004000000000000000000200000000000000200410c0000000000000000000000000000002000100000000000000100208600000000100208610c31c0000000001000000000000001002086000000000000080104300000000080104308618e000000000080000000000000080104308218000000004008218430c70004008218430c718e38c00004008218000000004008218430c70000000200410c21863800000410c218638c71c60000200410c00000000200410c218638c31c00100208610c31c638e3208610c31c638e71c71940208610c31c00100208610c31c638e30000104308618e31c71900208618e31c738e38ca0104308618e00000104308618e31c718e38c8218430c718e39cf1d6530c718e39c71ce78cb298430c718e38c8218430c718e39c71c65008218638c71ce78eb298430c71ce38e71c6594c218638c71c60008218638c71ce38e73c7594c31c638e71c779ef2da638e71c738e33ce794d31c638e71c7594c31c638e71c739e3aca610c31c738e3bcf796d31c638e79c718e32ca698e31c738e38ca010c31c738e39c71de7bcb698e39c71ce3acf79ef35c73ce39c71d653ce798e39c71ce78cb698e39c71ce38ef3de5b4c718e39e71d67bcf79ae39c71ce38e3086534c71ce38e71c6594c218e38e71c738eb3de7bcd71cf38e31c65b4f79ee38e71c738e32da63ce71c738e33ce794d71c738e79c759ef3de6b8e71c738e32da7bcf71c738e39c7186100a638e39c718e32ca698e31c73ce38c7196d3de7b8e39c718610ca6b8f39c71ce38c7186535c71ce38c719653ce798e39c71ce38cb69ef3dc71ce38c7186535c79ce38e71c638c3082000c71c638c3086534c71ce38e71c6184329ae3ce71c638c3082014c71c738e31c61843082638e31c6184329a63ce71c738e31c6194d71e738e31c61843082638e31c718e30c21841000000e30c2184100a638e39c718e30c2080131c718e30c21841000018e38c718610c20801000718610c2080531c71ce38c718610c2098e38c718610c20801000718638c30861040080000000061040080000c71c638c30861040000038c30861040080000001c618430820040000000030820040000638e31c61843082004001c6184308200400000000308218410020000000000000020000000000e30c218410020000000018410020000000000000c208010000000000000010000000000718610c20801000000000c20801000000000000001000080000000000000000000000000000006104008000000000000008000000000000000000400000000000000000000000000000030820040000000000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4436 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4436 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [2, 3, 4, 8, 9, 13, 14, 15]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [19, 20, 21, 24, 25, 27, 30, 31]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [33, 35, 36, 39, 40, 41, 42, 44]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [45, 46, 47, 50, 51, 52, 56, 57]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [58, 62, 63, 64, 68, 69, 73, 74]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [75, 79, 80, 81, 85, 86, 90, 91]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [92, 96, 98, 101, 102, 107, 112, 113]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [118, 123, 124, 127, 129, 133, 134, 135]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [139, 140, 145, 146, 150, 151, 152, 156]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [157, 158, 161, 162, 163, 167, 168, 169]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [172, 173, 175, 178, 181, 183, 184, 189]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [194, 195, 200, 204, 205, 206, 210, 211]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [212, 216, 217, 221, 222, 223, 227, 228]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [229, 233, 234, 238, 239, 240, 244, 245]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [246, 249, 250, 252, 255, 258, 260, 261]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [264, 265, 266, 271, 272, 276, 277, 281]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [282, 283, 287, 288, 289, 293, 294, 298]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [299, 300, 304, 305, 306, 309, 310, 315]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [316, 320, 321, 326, 327, 329, 331, 332]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [335, 337, 341, 342, 343, 347, 348, 349]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [353, 354, 358, 359, 360, 364, 365, 370]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [371, 375, 376, 377, 381, 383, 386, 387]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [392, 397, 398, 403, 408, 409, 412, 414]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [418, 419, 420, 424, 425, 429, 430, 431]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [435, 436, 437, 441, 442, 446, 447, 448]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [452, 453, 454, 457, 458, 460, 463, 466]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [468, 469, 474, 479, 480, 485, 489, 490]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [491, 495, 496, 497, 501, 502, 506, 507]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [508, 512, 513, 514, 518, 519, 523, 524]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [525, 529, 530, 531, 534, 535, 536, 537]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [540, 541, 542, 543, 545, 546, 547, 548]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [549, 551, 552, 554, 556, 557, 560, 561]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [562, 566, 567, 568, 572, 573, 574, 578]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [579, 583, 584, 585, 589, 591, 595, 596]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [600, 601, 602, 605, 606, 608, 611, 612]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [614, 616, 617, 620, 622, 623, 626, 627]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [628, 632, 633, 634, 637, 638, 639, 643]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [644, 645, 649, 650, 655, 656, 660, 661]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [662, 666, 667, 668, 671, 672, 673, 677]
theorem t38 : g38.all p=true := by decide
def g39 : List Nat := [678, 679, 682, 683, 685, 688, 691, 693]
theorem t39 : g39.all p=true := by decide
def g40 : List Nat := [694, 699, 704, 705, 710, 714, 715, 716]
theorem t40 : g40.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38 ++ g39 ++ g40
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39,t40]
#print axioms ok
end SevenProof.SerialCore164
