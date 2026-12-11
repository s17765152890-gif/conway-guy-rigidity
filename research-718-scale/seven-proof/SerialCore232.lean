import MaskPilot
namespace SevenProof.SerialCore232
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 550, 581, 587, 590, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000010000000001000000020910000000000000000000000000000001000000000000000000000000000000000000100000000000000000008000000000800000010488000000040000000824400000082440801049a64400000000040000000004000000082440000000000000004000000000400004008244000000020000000412200000041220400824d322000020910200412699120041269d12224d36e9900000002091000000209102004126991000010000100209100010020910209512699100001048810020934c890020934e8911269b74c801049a74488934dbf6488934fbb74cc9b75db2440801049a644801049a74488934dba640082440825449a644825449a7449af74dba6400824d3a24449a6dfb24449a7ddba664dbefd92224d3eedd3326dffedd3b26ddfeedd332ed9669d12224d36fd92224d3eedd7326dd76c951269d126bdd36fd926bdd36edd37efdf7ec911269f76e99936fff6e99936fff76ed9b7ffb74ec9b77fbb7ecdbf7fbf76edbb77fbf64ccb34fbb74cc9b7ffb75cc9b77fbbf7cdbf659af74dbb74dfff7dfb74dfbf7ddbb77dfbffdba664dbbfddbe66dfffddbb66ddfffdfb36fdfefddbb6eddfffdbb7eddfffddbb6edffedd3326ddfeedf336fdfeefdf36eddffffdf7edd37efdd76edf7fffff6eddf7efff76fd9f7eff76e99976eff7ed9bf7fff76edbb77fff6edfb77fff76fdbb7fff76edbb77fff7ecdbf7fbb74ccbb77fbf7cdfb77ffbf7ddbb7fffff7dbb75dfbf65dbf7dffffddbb67dfbbfdfb667dbbfddb2665dbffdbb6eddfffddbf6edfffddbb6eddfbfdfb66fdfffddb36eddfffdb33eddfeed9332edffefdf76eddf7efd976fdf7ffd976ed977acd37ed9f7eeff76c99d76fff6c99976ef96699937eff76edbb77eff7ed9bf6eff76c9b976fff6cdbb77ffb64ccbb7ffb64ccbb77cb24449bf7dfbf65dbb65deb24dfb65deb245cb24549b75db2675dbbe592224dfb65922245cb34dba665dbbfddb26e5dbffdb2665dbbe592224dfbed9332eddf2c91126fdb2c91122e592080132ed977ac9172c915209132c915208112080132ed964889172c904009132c9040081126dd76c99976ef96488937ed964889172c904009976cb24448b96482004899648200408904000044cb24548204482004000448200400004000044cb24100204482000000448200000004cbb65922245cb24100244cb2410020448200002265920801022410000002241000000020000000112080100001000000000100000000000000011208000000100000000010000000001132c90400811208000001120800000010000000089040000000800000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000044820000000400000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4563 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4563 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [8, 12, 15, 22, 25, 29, 32, 48]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [52, 55, 59, 62, 65, 69, 72, 76]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [92, 99, 102, 103, 106, 109, 116, 125]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [129, 132, 136, 138, 139, 142, 143, 146]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [147, 149, 153, 156, 160, 169, 176, 182]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [183, 186, 193, 196, 200, 213, 220, 226]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [230, 233, 237, 240, 264, 270, 273, 277]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [280, 284, 286, 290, 297, 304, 307, 308]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [310, 314, 317, 324, 330, 350, 354, 357]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [361, 364, 367, 368, 374, 381, 385, 394]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [401, 404, 407, 408, 411, 412, 418, 421]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [425, 434, 438, 441, 444, 445, 447, 448]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [451, 452, 455, 456, 458, 462, 465, 478]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [481, 485, 488, 491, 495, 498, 502, 518]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [522, 525, 532, 535, 539, 542, 558, 562]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [565, 569, 572, 575, 579, 582, 586, 602]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [609, 612, 615, 616, 619, 626, 642, 646]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [649, 652, 653, 656, 659, 663, 666, 670]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [686, 689, 692, 693, 696, 697, 703, 706]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [710]
theorem t19 : g19.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19]
#print axioms ok
end SevenProof.SerialCore232
