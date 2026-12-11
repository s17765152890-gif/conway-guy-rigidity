import MaskPilot
namespace SevenProof.SerialCore165
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 570, 581, 587, 592, 594]
def d : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000100000000000000100208500000000000000000000000000000010000000000000000000800000000000000801042800000000000000000000000000000080004000000000000004008214000000004008214438a540000000004000000000000004008214000000000000200410a00000000200410a21c52a000000000200000000000000200410a208500000000100208510e29500100208510e29d53ea94000100208500000000100208510e295000000080104288714a80000104288714ea9f54a000080104280000000080104288714eb8a54004008214438a754faa58214438a754fabf55f2c408214438a54004008214438a75cfaa50000410a21c53aa7d52c00821c53aa7d5faaf9620410a21c52a00000410a21c53ae7dd7bea9608510e29d53eaff57cb1e29d53eefd57ebf9678d10e29d53ea9608510e29d73eefdf7cb10208714ea9f57fabe58d10e29f77eabf57cb3c688714ea9f54a00208714eb9f77efbffddf2c78a754fabf55fafed9f34fbbf75ffbe5deb7c79a754fabf55f2c78a75cfbbf7dfffef9e34438a7d5faafd7f6cf9a75cfbbffdf2ae59e3cd3aa7d5faaf9620438e7ddfbeffdf7effb67cd3eafd57eaf977edfbe7ddffeffd77cf1f6bdd3eafd57ebf967cd3eefdf7fefbf7fdf3e69d53eaff57cbbf6fdf3eefdf7fefbe708b1e69f57eabf57cb3c68873efbff7dfbbe7dfb7ee9f57fabe55cb3e7dff7efbff7dfbbe59f34febf55fabe5deb7c79f75ffbffddf3efdbf74fabf55fabe59f36ffbf7dffbefddf38e10234faafd5f2ae59e3cd3aa7dffeef9d72cf9b7f5faafd5f28e1163cfbfffdf7eef9d728f1a7d57eaf9572cf1f6bdd3effd77eef967cdbfafd57eaf95728f1a7ddffefbf77ceb947082002957cab94708b1e69f57eabf77ca38458d3eaff57cab9470820469f7dfbbe75ca38450834abe55ca38458f34febf55fbbe55ca3c69f57fabe55ca38450834abef5df3ae51c22841000002a51c228410234faafd5f2ae51c20801a55f2ae51c22841000052af9d728e11420801001528e11420811a7d57eaf95728e11420d2af95728e11420801001528eb94708a10400800000000a1040080002957cab94708a10400000a94708a10400800000054a384508200400000000508200400014abe55ca38450820040054a384508200400000000508228410020000000000000020000000002a51c2284100200000000284100200000000000014208010000000000000010000000001528e1142080100000000142080100000000000000100008000000000000000000000000000000a104008000000000000008000000000000000000400000000000000000000000000000050820040000000000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4437 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4437 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [1, 3, 10, 12, 14, 20, 21, 23]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [26, 27, 32, 33, 34, 37, 39, 40]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [41, 43, 44, 45, 46, 50, 51, 57]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [63, 74, 80, 87, 91, 97, 98, 104]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [111, 114, 121, 125, 127, 128, 134, 136]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [138, 147, 149, 151, 157, 158, 160, 162]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [164, 168, 169, 171, 174, 175, 181, 182]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [188, 198, 205, 211, 222, 228, 235, 239]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [245, 246, 248, 251, 252, 258, 259, 262]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [264, 265, 273, 275, 282, 284, 286, 288]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [295, 297, 299, 305, 306, 308, 312, 317]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [319, 322, 328, 329, 330, 335, 336, 342]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [346, 348, 359, 372, 376, 382, 383, 389]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [396, 399, 406, 410, 412, 413, 419, 421]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [423, 430, 432, 434, 436, 443, 445, 447]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [453, 454, 456, 459, 460, 466, 467, 470]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [473, 483, 490, 496, 507, 513, 520, 524]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [530, 531, 535, 536, 537, 541, 542, 543]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [544, 546, 547, 548, 549, 551, 553, 554]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [555, 558, 560, 561, 567, 569, 571, 573]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [580, 582, 584, 591, 595, 597, 601, 602]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [604, 607, 608, 613, 614, 615, 620, 621]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [624, 626, 627, 631, 633, 635, 637, 638]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [644, 657, 661, 667, 668, 672, 674, 678]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [679, 681, 684, 685, 691, 692, 695, 698]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [706, 708, 715, 717]
theorem t25 : g25.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25]
#print axioms ok
end SevenProof.SerialCore165
