import MaskPilot
namespace SevenProof.SerialCore184
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 550, 570, 581, 587, 590, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000001000010020910000000000000000000000000000001000000000000000000000000000008000080104880000000000000000000000000000008000000000000000000000004000040082440825449a6440000000000000000000400004008244000000000000000002000020041220412a24d3220000000000000000000200002004122000000000000000001002091020951269d126bdd36e99000000000100001002091020951269910000000000008010488104a8934e8935ee9b74c8000000000800008010488104a8934c8800000000000400825449a7449af74dbf74dfbf75db24000040082440825449a7449af74dba64000000200412a24d3a24d7ba7dfba6fdfbaed92000020041220412a24d3a24d7ba6dd320000001002095126bdd36fdd3fffdf7efdd77efd96490020951269d126bdd36fdd37efdd76c90000104a8935ee9f7ee9ff7efff7eebbf7ecb2480104a8934e8935ee9b7ee9bf7eebb6480000825449af74ffff7ffbf7fffff7dfbf65def24925449af74dbf74dfff7dfbf75dfbf6592400825d7ba7fdfbffdfbfffdfbffdfb2ef592492a24d7ba6dfba6fdfbefdfbaefdfb2c9200412ebdd3fefdffffffffefdffffd977ac935b5926bdd37ffdf7efdf7fffdf7efd977bc92495126bff7effff7ffff7effff7effd648a924935ee9bf7efbf7eebbf7efbf7ecbbd64924a8935ffbf7fffbf7ffff7fffbf7feb24549249ef74dfbf7dffff7dfbf7dfff65deb24d6d649af74dffffdfbffffffffdfbfe5deba4100249a6fdfbaefdfbefdfb2efdb2ef5922a4924d7ba6fdffefdfffefdffefdff2ef5d2080124d37efdd77efdf7ffd977ed977ac91524927bdd37efdf7fffff7efff7fff977ac9152080000936ebbf7ecbbf6cbbd648b9648a904009269bf7eebbf7ffbf7fcbbf7cbbd648a904000049b75dfbf65dfb65deb245cb245482004934dfbf75dfbf7dfffe5dfb65deb245482004000000265db2ef5922e5922a4102241002000024dbaefdfb2efdf2ef5922e5922a41002000000132ed977ac9172c91520811208010000126dd77efd977ed977ac9172c91520801000000000000899648a90408904008000080000000009976cbbd648b9648a904089040080000000000044cb24548204482004000040000000004cbb65deb245cb245482044820040000000000000000022410020000200000000000000000002265922a4102241002000020000000000000000011208010000100000000000000000001132c91520811208010000100000000000000000000000080000000000000000000000000000008904008000080000000000000000000000000000400000000000000000000000000000044820040000400000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4475 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4475 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [1, 5, 12, 19, 25, 32, 39, 42]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [43, 45, 49, 54, 56, 59, 60, 62]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [63, 65, 66, 68, 69, 71, 72, 74]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [75, 77, 79, 81, 82, 83, 85, 86]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [88, 89, 92, 94, 105, 112, 129, 136]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [156, 173, 180, 191, 193, 196, 197, 199]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [200, 202, 203, 204, 206, 208, 210, 211]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [213, 214, 216, 217, 219, 220, 222, 223]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [225, 226, 231, 236, 240, 242, 243, 246]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [253, 260, 266, 284, 290, 297, 304, 310]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [324, 327, 328, 330, 334, 339, 341, 344]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [345, 347, 348, 350, 351, 354, 356, 359]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [362, 364, 367, 368, 370, 371, 373, 374]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [377, 379, 384, 388, 390, 391, 394, 414]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [421, 458, 465, 475, 476, 478, 482, 487]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [489, 493, 495, 496, 498, 499, 500, 501]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [502, 504, 505, 506, 507, 508, 509, 511]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [512, 513, 515, 516, 518, 519, 521, 522]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [525, 527, 528, 531, 538, 545, 549, 551]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [555, 562, 569, 575, 582, 589, 595, 599]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [606, 609, 612, 613, 615, 619, 624, 626]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [629, 630, 632, 633, 635, 636, 637, 639]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [641, 643, 644, 646, 647, 649, 650, 652]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [653, 655, 656, 658, 659, 662, 664, 669]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [673, 675, 676, 679, 686, 699, 706]
theorem t24 : g24.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24]
#print axioms ok
end SevenProof.SerialCore184
