import MaskPilot
namespace SevenProof.SerialCore182
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 550, 570, 581, 587, 590, 592]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000001000010020940000000000000000000000000000001000000000000000000000000000008000080104a0000000000000000000000000000000800000000000000000000000400004008250082504b2d40000000000000000000040000400825000000000000000000200002004128041282596a000000000000000000002000020041280000000000000000010020940209412cb512cb596fad00000000001000010020940209412cb5000000000000080104a0104a0965a8965acb7d6800000000008000080104a0104a0965a800000000000040082504b2d44b2d65bef65beb7d7da4000004008250082504b2d44b2d65beb4000000020041282596a2596b2df7b2df5bebed2000002004128041282596a2596b2df5a0000000100209412cb596fbd96fbdf7fedf5f6bed348100209412cb512cb596fbd96fadf5f6900000104a0965acb7decb7d6fbff6fafb5f69a4080104a0965a8965acb7decb7d6fafb480000082504b2d65bef7dffb7dffbff7dafb4d69e4182504b2d65bef65bef7dffb7d7dafb4d2040082596b2df5beffdbefedffbfd7da6b4d20c1282596b2df7b2df5beffdbebed7da690200412cb596fadf7feffff6ffdffbed35a690729c12cb596fbdf7fedf7feffdf6bed35a790609412cb7d6fbfb7ffff7fedfdf6bed34829060965acb7d6fbff6fafb7fefb5f69ad348304a0965beb7dfdbff7ffff6fefb5f69a4148304f2d65beb7dffbff7dbff7defb4d69a41ca704b2d65beffdffb7fffbff7dafb4d69a4100204b2df5bebedffbed7da6f7da6b4d20a4182596b2df5feffdbfbedffbed7da6b4d2080102596fadf5f6ffdf7bed37bed35a690520c13cb596fadf7feffdf6ffdf7bed35a69052080000096fafb5f69bdf69ad348ad348290400812cb7d6fafb7fefb5f69bdf69ad3482904000004b7d7dafb4defb4d69a4569a414820040965beb7d7dbff7defb4defb4d69a4148200400000002d7da6b4d22b4d20a4100a410020000025bebed7da6f7da6b4d22b4d20a41002000000016bed35a6915a690520805208010000012df5f6bed37bed35a6915a6905208010000000000000ad348290402904008000080000000000b5f69ad348ad348290402904008000000000000569a41482014820040000400000000005afb4d69a4569a4148201482004000000000000000000a4100200002000000000000000000002b4d20a4100a4100200002000000000000000000520801000010000000000000000000015a690520805208010000100000000000000000000000080000000000000000000000000000002904008000080000000000000000000000000000400000000000000000000000000000014820040000400000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4473 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4473 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [1, 7, 10, 21, 27, 30, 32, 38]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [41, 43, 44, 47, 49, 52, 54, 55]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [58, 60, 61, 63, 64, 65, 66, 67]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [70, 71, 72, 73, 74, 76, 77, 79]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [81, 82, 83, 84, 85, 87, 88, 90]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [93, 94, 96, 99, 105, 107, 110, 116]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [124, 127, 138, 158, 161, 169, 175, 178]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [180, 186, 189, 191, 192, 195, 197, 198]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [200, 201, 202, 203, 204, 206, 208, 209]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [211, 212, 213, 214, 215, 218, 219, 220]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [221, 222, 224, 225, 230, 231, 233, 236]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [238, 241, 242, 244, 247, 253, 255, 258]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [264, 275, 286, 292, 295, 306, 312, 317]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [323, 326, 328, 329, 332, 334, 337, 339]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [340, 343, 345, 346, 348, 349, 350, 351]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [352, 356, 357, 359, 361, 362, 366, 367]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [368, 369, 370, 372, 373, 375, 378, 379]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [381, 384, 386, 389, 390, 392, 395, 401]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [412, 423, 426, 443, 454, 460, 463, 465]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [471, 474, 476, 477, 480, 482, 485, 487]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [488, 491, 493, 494, 496, 497, 498, 499]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [500, 502, 503, 504, 505, 506, 507, 508]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [509, 511, 513, 514, 515, 516, 517, 518]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [520, 521, 523, 526, 527, 529, 532, 538]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [540, 543, 549, 551, 557, 560, 571, 577]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [580, 582, 588, 591, 597, 602, 608, 611]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [613, 614, 617, 619, 622, 624, 625, 628]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [630, 631, 633, 634, 635, 636, 637, 639]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [641, 642, 644, 645, 646, 647, 648, 651]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [652, 653, 654, 655, 657, 658, 660, 663]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [664, 666, 669, 671, 674, 675, 677, 680]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [686, 688, 697, 708, 711]
theorem t31 : g31.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31]
#print axioms ok
end SevenProof.SerialCore182
