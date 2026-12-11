import MaskPilot
namespace SevenProof.SerialCore166
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 570, 581, 587, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000400000000000000400820c0000000000000000000000000000004000000000000000000200000000000000200410600000000000000000000000000000020001000000000000001002083000000001002087106187000000000100000000000000100208300000000000008010418000000008010438830c380000000008000000000000008010418820c00000000400821c41861c00400821c418e3cc38e18000400820c00000000400821c41861c000000200410e20c30e00000410e20c71e61c70c000200410600000000200410e20c71e618700100208710638f30e38608710638f31e79e71c304208710618700100208710638f30e38600010438831c79871c30020871c798f3cf38e18210438830c38000010438831c798f3cf38e1821c418e3cc79e79c70c38e3dc79e79cf3cf1861c418e3cc38e1821c418e3cc79e79c70c10821c71e63cf3ce3861c418e3cf3ce79e78c30e20c71e61c70c00820c71e63cf3de79e79c30e38f31e79e73cf3e61c71e7bef3cf3c678f30638f31e79e71c30638f71e79ef3cf3ce18710638f3cf39e79f30e38f31e79e79e33c71831c798f3cf38e18210638f3cf79e79ef3cf9871c79e79cf3cf19f3cf98f3cf7df79e78c19e3cc79e79cf3cf1871c79efbcf3cf79e7cc38e3cc79e79e78cf9e7cc79e7bcf3cf3c608e1863cf3ce79e78c30e20c79e79e7bcf3c67cf3e63cf3cf3c678e3867cf3de79e7bef3c71c31e79e73cf3c678f3063cf3df7de79e33e79f31e79e73cf3c71c33e79ef3cf3de79e38c10830e39e79e33c71831c798f3cf3cf19e38e19f3cf39e79e38c11c30e79e79ef3cf1de38c1871cf3cf19e38c19e3cc79e79efbcf1c70cf9e79cf3cf19e38e1873cf3cf79e78cf1c60820061c70cf1c608e1863cf3ce79e78e30470c38e79e78cf1c70821061c73cf3c678e30470830e38678e30470c31e79e73cf3c778e3861c73cf3c678e30470830e39e79e33c718238410000038618238410830e39e79e33c71c20801871c33c718238410000c38e19e38c11c20801001c30c11c20841871cf3cf19e38c11c20c38e19e38c11c20801001c30cf1c608e10400800000000c10400800061c70cf1c608e10400000e18608e10400800000070c304708200400000000608200400030e38678e30470820040070c30470820040000000060823041002000000000000002000000000386182384100200000000304100200000000000018208010000000000000010000000001c30c11c2080100000000182080100000000000000100008000000000000000000000000000000c104008000000000000008000000000000000000400000000000000000000000000000060820040000000000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4438 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4438 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [2, 3, 8, 9, 14, 15, 20, 21]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [22, 25, 26, 27, 28, 31, 32, 33]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [34, 38, 39, 40, 42, 43, 44, 45]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [46, 49, 50, 51, 56, 57, 62, 63]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [68, 69, 74, 75, 80, 85, 86, 91]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [92, 97, 98, 99, 102, 103, 109, 110]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [115, 116, 122, 123, 126, 127, 128, 133]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [134, 139, 140, 145, 146, 151, 152, 157]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [158, 159, 162, 163, 168, 169, 170, 174]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [175, 176, 180, 181, 182, 183, 186, 187]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [193, 194, 199, 200, 205, 210, 211, 216]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [217, 222, 223, 228, 234, 239, 240, 245]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [246, 247, 251, 252, 253, 257, 258, 259]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [260, 263, 264, 265, 270, 271, 276, 277]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [282, 283, 287, 288, 293, 294, 299, 300]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [305, 306, 307, 310, 311, 316, 317, 318]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [323, 324, 327, 328, 329, 330, 331, 334]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [335, 336, 341, 342, 347, 348, 353, 359]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [365, 370, 371, 376, 377, 382, 383, 384]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [387, 388, 394, 395, 400, 401, 407, 408]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [411, 412, 413, 418, 419, 424, 425, 430]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [431, 435, 436, 441, 442, 447, 448, 453]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [454, 455, 459, 460, 461, 465, 466, 467]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [468, 471, 472, 478, 479, 484, 485, 490]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [495, 496, 501, 502, 507, 508, 513, 518]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [519, 524, 525, 530, 531, 532, 536, 537]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [538, 541, 542, 543, 544, 545, 547, 548]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [549, 552, 553, 554, 555, 556, 559, 560]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [561, 562, 566, 567, 568, 572, 573, 578]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [579, 584, 585, 591, 595, 596, 601, 602]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [603, 607, 608, 609, 612, 613, 614, 615]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [616, 619, 620, 621, 625, 626, 627, 632]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [633, 636, 637, 638, 643, 644, 649, 650]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [655, 656, 661, 662, 667, 668, 669, 672]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [673, 678, 679, 680, 684, 685, 686, 690]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [691, 692, 693, 696, 697, 703, 704, 709]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [710, 715, 716]
theorem t36 : g36.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36]
#print axioms ok
end SevenProof.SerialCore166
