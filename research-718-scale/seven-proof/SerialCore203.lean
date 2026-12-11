import MaskPilot
namespace SevenProof.SerialCore203
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 570, 581, 587, 590, 592, 593]
def d : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000040082580000000000000000000000000000004000000000000000000000000000000000200412c0000000000000000000000000000002000000000000000000000000000000000100209612cb7c0000000000000000000000001002096000000000000000000000000000080104b0965be000000000000000000000000080104b000000000000000000000000000040082584b2df5beffc000000000000000000040082584b2df0000000000000000000000000412c2596fadf7fe0000000000000000000200412c2596f8000000000000000000000000209612cb7d6fbff7ffff40000000000000100209612cb7d6fbff000000000000000000010020965beb7dffbffffa0000000000000000104b0965beb7dff8000000000000000000080104b2df5beffdffffffffed00000000000082584b2df5beffdffffd0000000000000040082584b2df7fefffffffff680000000000000082596fadf7feffffe80000000000000000412c2596fbff7fffffffffff7da4000000000412cb7d6fbff7ffffffffb400000000000209612cb7d6fbfffffffffffbed2000000000000012cb7dffbffffffffda0000000000000020965beb7dfffffffffffdffbed348000000000965beffdfffffffffffdf69000000000104b2df5beffdffffffffeffdf69a4000000000000025befffffffffffefb4800000000000004b2df7fefffffffff7fefb5f69a4100000000012df7fffffffffff7fefb4d20000000002596fbff7fffffffffff7dafb4d20800000000000000b7ffffffffbff7da690000000000000096fbfffffffffffbed7da690d208000000000005bffffffffdffbed7da69040000000004b7dfffffffffffdffbed348690400000000000000002ffffeffdf6bed3482000000000000002dffffffffeffdf69a43482004000000000000017ffff7fefb5f69a434820000000000016fffffffff7fefb5f69a4100200000000000000000003ff7dafb4d21a4100000000000000000bffffbff7dafb4d2080100000000000000000001ffbed7da690d20801000000000000005ffffdffbed7da690d2080000000000000000000000003ed34869040080000000000000000000ffdf6bed34869040000000000000000000000001f69a4348200400000000000000000007fefb5f69a434820040000000000000000000000000001a410020000000000000000000000000fb4d21a410020000000000000000000000000000d2080100000000000000000000000007da690d20801000000000000000000000000000000000080000000000000000000000000000006904008000000000000000000000000000000000400000000000000000000000000000034820040000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4516 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4516 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [24, 30, 33, 35, 36, 38, 39, 40]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [41, 42, 43, 44, 45, 46, 47, 48]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [49, 50, 51, 52, 53, 54, 55, 56]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [57, 58, 59, 60, 61, 62, 63, 64]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [65, 66, 67, 68, 69, 70, 71, 72]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [73, 74, 75, 76, 77, 78, 79, 80]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [81, 82, 83, 84, 85, 86, 87, 88]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [89, 90, 91, 92, 93, 95, 96, 98]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [101, 102, 104, 107, 113, 124, 161, 172]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [178, 181, 183, 189, 192, 194, 195, 198]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [200, 201, 203, 204, 205, 206, 207, 209]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [210, 211, 212, 213, 214, 215, 216, 217]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [218, 219, 220, 221, 222, 223, 224, 225]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [226, 227, 228, 229, 230, 231, 232, 233]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [234, 235, 236, 237, 238, 239, 240, 241]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [242, 243, 244, 245, 246, 247, 249, 250]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [252, 255, 261, 309, 320, 326, 329, 331]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [332, 335, 337, 338, 340, 341, 342, 343]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [344, 345, 346, 347, 348, 349, 350, 351]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [352, 353, 354, 355, 356, 357, 358, 359]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [360, 361, 362, 363, 364, 365, 366, 367]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [368, 369, 370, 371, 372, 373, 374, 375]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [376, 377, 378, 380, 381, 383, 386, 387]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [389, 392, 398, 409, 457, 463, 466, 468]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [474, 477, 479, 480, 483, 485, 486, 488]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [489, 490, 491, 492, 494, 495, 496, 497]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [498, 499, 500, 501, 502, 503, 504, 505]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [506, 507, 508, 509, 511, 512, 513, 514]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [515, 516, 517, 518, 519, 520, 521, 522]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [523, 524, 525, 526, 527, 528, 529, 530]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [531, 532, 533, 534, 535, 536, 537, 538]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [539, 540, 541, 542, 543, 544, 545, 546]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [547, 548, 549, 551, 552, 554, 557, 605]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [611, 614, 616, 617, 620, 622, 623, 625]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [626, 627, 628, 629, 630, 631, 632, 633]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [634, 635, 636, 637, 638, 639, 640, 641]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [642, 643, 644, 645, 646, 647, 648, 649]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [650, 651, 652, 653, 654, 655, 656, 657]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [658, 659, 660, 661, 662, 663, 664, 665]
theorem t38 : g38.all p=true := by decide
def g39 : List Nat := [666, 667, 668, 669, 670, 671, 672, 673]
theorem t39 : g39.all p=true := by decide
def g40 : List Nat := [674, 675, 676, 677, 678, 679, 680, 682]
theorem t40 : g40.all p=true := by decide
def g41 : List Nat := [683, 685, 688, 694]
theorem t41 : g41.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38 ++ g39 ++ g40 ++ g41
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39,t40,t41]
#print axioms ok
end SevenProof.SerialCore203
