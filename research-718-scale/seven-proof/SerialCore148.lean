import MaskPilot
namespace SevenProof.SerialCore148
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 581, 587, 590, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000010000000001000010020910000000000000000000000000000001000000000000000000080000000008000000104880000000000000000000000000000008000400000000040000400824400040082440825449a6440000000004000000000400004008244000000020000000412200000041220400824d3220000000002000000000200010004122209100010020910209512699120951269d126bdd36e990000100209100010020910209512699100001048810020934c890020934e8911269b74c800000010488004001048882460935cc9a644825449a7449af74dbf649af74dbb74dfbf75db2440825449a644825449a7449af74dba6400824d3a24449a6dfb24449a7ddba664dbaed9220000824d322091824d73269d9a6fdf36fd926bdd36edd37ffdf7edd3fefdf76edd77efd9669d126bdd36fd926bdd36edd37efdf7ec911269f76e99936fff6e9d936fff76e99976cb34c8801269b7cc9a7669bf7cdbb76ffff7dfb74ffbf7ddbb7ffffffdbb77ffbf7ddbf65def74dbb74dfff7dfb74dfbf7ddbb77dfbffdba764dbffddbf66dfffddbb76dfbffdfb26659a6dd32024dbefdf36eddbfefdf76edfffffff6eddffeffb76fdffffdf76eddffffdf7edd37efdd76edf7fffff6eddf7efff76fd9f7fff76eddb7ffff7eddbfefff76eddf7efff6c88936ebb64889b7ffbf7ddbb77ffbfeddbf7ffff6ddbb77fff7cdfb77ffbf7ddbb7fffff7dbb75dfbf65dbf7dffffddbb77dffffdfb76ffbffddbb7ffffffdbb77dfbfeddbb67dfbed920265db2cd3326fdffefdb76eddfffdb37eddffed9372edffefdf76eddf7efd976fdf7ffd976ed977bdd37eddf7efff76edfffffff6eddf7eff976fdf7fffb76ed9f7ecb372c99f6cb2400899669b74ccbb77ffb64dcbb7ffb64ccbb77cb24449bf7dfbf65dbb65deb24dfb65deb245cb34dfbf75dbb77dfbfe5dbf7dfff65dbb65deb24dfb67dfb2cdcb2675920c4822659208000224dbaed9332eddf2c91126fdb2c91122e592080132ed977ac9172c915209132c9152081126dd77efd976ed977ac937ed977ac9172c915209132c99d648312088904001000890400000009976cb24448b96482004899648200408904000044cb24548204482004000448200400004cbb65deb245cb24548244cb2454820448200400044822241000400020000000002000000000226592080102241000000224100000002000000011208010000100000000010000000001132c91520811208010001120801000010000000001000080000000000000000000000000000008904000000080000000008000000000000000000400000000000000000000000000000044820040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4415 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4415 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [1, 5, 8, 11, 12, 14, 15, 17]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [18, 19, 21, 22, 23, 25, 26, 29]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [32, 45, 52, 58, 62, 65, 69, 72]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [76, 89, 99, 102, 106, 109, 116, 136]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [139, 142, 146, 149, 153, 156, 160, 176]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [182, 183, 186, 193, 196, 200, 213, 220]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [226, 230, 233, 237, 240, 264, 270, 273]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [277, 280, 284, 286, 290, 297, 304, 307]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [308, 310, 314, 317, 324, 330, 350, 354]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [357, 361, 364, 368, 374, 394, 401, 404]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [408, 411, 421, 434, 438, 441, 445, 448]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [478, 481, 485, 488, 492, 498, 505, 515]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [518, 522, 525, 529, 532, 535, 536, 542]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [549, 555, 558, 561, 562, 564, 565, 567]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [568, 569, 571, 572, 573, 575, 576, 579]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [580, 582, 586, 589, 595, 598, 599, 602]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [604, 605, 608, 609, 612, 613, 615, 616]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [619, 626, 639, 646, 649, 652, 656, 659]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [663, 666, 670, 686, 689, 692, 693, 696]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [703, 706, 710]
theorem t19 : g19.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19]
#print axioms ok
end SevenProof.SerialCore148
