import MaskPilot
namespace SevenProof.SerialCore322
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [550, 570, 581, 587, 590, 592, 593]
def d : Nat := 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100001002096000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400004008258082584b2df00000000000000000000400004008258000000000000000000000000000000400000000000000000000000000000000000000000000000000000000010020960209612cb7d2cb7d6fbff0000000001000010020960209612cb7c0000000000000000000100001002096000000000000000000000000000000000000000000000000000040082584b2df4b2df5beffdbeffdffffd00004008258082584b2df4b2df5beffc000000000400004008258082584b2df0000000000000000000000000000000000000000000000000209612cb7d6fbff6fbff7ffff7ffffffffb40209612cb7d2cb7d6fbff6fbff7ffff400010020960209612cb7d2cb7d6fbff0000000000000000000000000000000000000000000000104b2df5beffdffffdffffffffffffffffdf6d84b2df5beffdbeffdffffdffffffffed0082584b2df4b2df5beffdbeffdffffd0000000000000000000000000000000000000000000002596fbff7fffffffffffffffffffff7fefb6db7d6fbff7ffff7ffffffffffffffff7db612cb7d6fbff6fbff7ffff7ffffffffb4000000000000000000000000000000000000000000004b7dffffffffffffffffdffffdffbed7db6dbeffdfffffffffffffffffffffdffbedb6df5beffdffffdffffffffffffffffdf690000000000000000000000000000000000000000000016fffffffff7ffff7fefb7fefb5f69a436df7ffffffffffffffff7ffff7fefb5f6db6fbff7fffffffffffffffffffff7fefb4d20000000000000000000000000000000000000000000005ffffdffbedffbed7da697da690d20805bffffffffdffffdffbedffbed7da690db7dffffffffffffffffdffffdffbed7da690400000000000000000000000000000000000000000000007fefb5f69a5f69a434820348200400017ffff7fefb7fefb5f69a5f69a43482016fffffffff7ffff7fefb7fefb5f69a4348200000000000000000000000000000000000000000000000007da690d2080d20801000010000000001ffbed7da697da690d2080d2080100005ffffdffbedffbed7da697da690d20801000000000000000000000000000000000000000000000000000034820040000400000000000000000001f69a4348203482004000040000000007fefb5f69a5f69a434820348200400000000000000000000000000000000000000000000000000000000010000000000000000000000000000000d2080100001000000000000000000007da690d2080d208010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000034820040000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4781 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4781 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [44, 55, 61, 64, 67, 70, 73, 76]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [82, 84, 87, 93, 104, 124, 192, 198]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [201, 203, 204, 206, 207, 208, 209, 210]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [211, 212, 213, 214, 215, 216, 217, 218]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [219, 220, 221, 222, 223, 224, 225, 226]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [227, 228, 229, 230, 231, 232, 233, 234]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [235, 236, 237, 238, 239, 240, 241, 242]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [243, 244, 245, 246, 247, 248, 249, 250]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [251, 252, 253, 254, 255, 256, 257, 258]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [259, 260, 261, 262, 263, 264, 265, 266]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [267, 268, 269, 270, 271, 272, 273, 274]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [275, 276, 277, 278, 279, 280, 281, 282]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [283, 284, 286, 287, 288, 289, 290, 291]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [292, 293, 294, 295, 296, 297, 298, 299]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [300, 301, 302, 303, 304, 305, 306, 307]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [308, 309, 310, 311, 312, 313, 314, 315]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [316, 317, 318, 319, 320, 321, 322, 323]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [324, 325, 326, 327, 328, 329, 330, 331]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [332, 333, 334, 335, 336, 337, 338, 339]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [340, 341, 342, 343, 344, 345, 346, 347]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [348, 349, 350, 351, 352, 353, 354, 355]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [356, 357, 358, 359, 360, 361, 362, 363]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [364, 365, 366, 367, 368, 369, 370, 371]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [372, 373, 374, 375, 376, 377, 378, 379]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [380, 381, 382, 383, 384, 386, 389, 426]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [446, 457, 463, 466, 477, 483, 486, 488]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [494, 497, 499, 500, 503, 505, 506, 508]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [509, 511, 514, 517, 520, 526, 614, 625]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [631, 634, 636, 642, 645, 648, 651, 654]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [657, 663, 674]
theorem t29 : g29.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29]
#print axioms ok
end SevenProof.SerialCore322
