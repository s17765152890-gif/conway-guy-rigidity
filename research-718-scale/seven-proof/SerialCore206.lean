import MaskPilot
namespace SevenProof.SerialCore206
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 570, 581, 587, 592, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000400821c0000000000000000000000000000004000000000000000000000000000000000200410e0000000000000000000000000000002000000000000000000000000000000000100208710e39f000000000000000000000000100208700000000000000000000000000008010438871cf80000000000000000000000008010438000000000000000000000000000400821c438e7dcfbef8000000000000000000400821c438e7c000000000000000000000000410e21c73ee7df7c000000000000000000200410e21c73e000000000000000000000000208710e39f73effff7df7c000000000000100208710e39f73efbe00000000000000000010020871cfb9f7fffbefbe00000000000000010438871cfb9f7df00000000000000000008010438e7dcfbfffdfffffbef9c0000000000821c438e7dcfbfffdf7df0000000000000400821c438e7dfffefffffdf7ce0000000000000821c73ee7dfffefbef8000000000000000410e21c73effff7fffffffff7df3840000000410e39f73effff7ffffefbe70000000000208710e39f73efffffffffffbef9c20000000000010e39f7fffbfffff7df3800000000000020871cfb9f7ffffffffffdfffef9c7080000000871cfbfffdfffffffffdf7ce1000000010438e7dcfbfffdffffffeffff7ce3840000000000021cfbefffffffffefbe70800000000000438e7dfffefffffff7fffbe77ce3841000000010e7df7fffffffff7fffbe71c2000000021c73effff7ffffffffffdf3be71c20800000000000039f7dfffffbfffdf38e1000000000000873efbffffffffffef9df38e11c2080000000001cfbefffffdfffef9df38e1040000000439f7dfffffffffdfffef9c708e1040000000000000003efbeffff7cef9c70820000000000000e7df7ffffeffff7ce38470820040000000000001f7df7fffbe77ce3847082000000000073efbfffff7fffbe77ce38410020000000000000000001f7df3be71c238410000000000000000fbefbfffdf3be71c208010000000000000000000fbef9df38e11c2080100000000000007df7dfffef9df38e11c208000000000000000000000000f9c708e1040080000000000000000007df7cef9c708e1040000000000000000000000007ce38470820040000000000000000003efbe77ce384708200400000000000000000000000000038410020000000000000000000000003e71c238410020000000000000000000000000001c208010000000000000000000000001f38e11c2080100000000000000000000000000000000008000000000000000000000000000000e104008000000000000000000000000000000000400000000000000000000000000000070820040000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4520 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4520 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [20, 26, 32, 33, 37, 38, 39, 40]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [42, 43, 44, 45, 46, 47, 48, 49]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [50, 51, 52, 53, 54, 55, 56, 57]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [58, 59, 60, 61, 62, 63, 64, 65]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [66, 67, 68, 69, 70, 71, 72, 73]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [74, 75, 76, 77, 78, 79, 80, 81]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [82, 83, 84, 85, 86, 87, 88, 89]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [91, 92, 93, 94, 98, 99, 100, 104]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [105, 111, 128, 157, 174, 180, 181, 185]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [191, 192, 196, 197, 198, 202, 203, 204]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [205, 207, 208, 209, 210, 211, 213, 214]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [215, 216, 217, 218, 219, 220, 221, 222]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [223, 224, 225, 226, 227, 228, 229, 230]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [231, 232, 233, 234, 235, 236, 237, 238]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [239, 240, 241, 242, 243, 245, 246, 247]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [248, 252, 253, 259, 265, 305, 322, 328]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [329, 333, 334, 335, 339, 340, 341, 342]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [344, 345, 346, 347, 348, 349, 350, 351]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [352, 353, 354, 355, 356, 357, 358, 359]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [360, 361, 362, 363, 364, 365, 366, 367]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [368, 369, 370, 371, 372, 373, 374, 376]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [377, 378, 379, 383, 384, 385, 389, 390]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [396, 413, 459, 465, 466, 470, 476, 477]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [481, 482, 483, 487, 488, 489, 490, 492]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [493, 494, 495, 496, 498, 499, 500, 501]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [502, 503, 504, 505, 506, 507, 508, 509]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [511, 512, 513, 514, 515, 516, 517, 518]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [519, 520, 521, 522, 523, 524, 525, 526]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [527, 528, 529, 530, 531, 532, 533, 534]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [535, 536, 537, 538, 539, 540, 541, 542]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [543, 544, 545, 546, 547, 548, 549, 554]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [555, 561, 567, 607, 613, 614, 618, 619]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [620, 624, 625, 626, 627, 629, 630, 631]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [632, 633, 634, 635, 636, 637, 638, 639]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [640, 641, 642, 643, 644, 645, 646, 647]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [648, 649, 650, 651, 652, 653, 654, 655]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [656, 657, 658, 659, 660, 661, 662, 663]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [664, 665, 666, 667, 668, 669, 670, 671]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [672, 673, 674, 675, 676, 678, 679, 680]
theorem t38 : g38.all p=true := by decide
def g39 : List Nat := [681, 685, 686, 692, 698]
theorem t39 : g39.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38 ++ g39
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39]
#print axioms ok
end SevenProof.SerialCore206
