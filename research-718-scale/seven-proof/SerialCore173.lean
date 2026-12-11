import MaskPilot
namespace SevenProof.SerialCore173
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 570, 587, 590, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000010000000000000010000930000000000000000000000000000001000000000000000000080000000000000080004980000000000000000000000000000008000400000000000000400024c00000000400024c0126dc000000000400000000000000400024c000000000000200012600000000200412600936e000000000200000000000000200012600930000000010000930049b70010020931049b704dbf600010000930000000010000930049b700000008010498024db8000010498934db826dfb00008000498000000008000498024db926dc00400824c0126dc136fd824c49a6fcd36fd937fd90024c0126dc00400024c4126dc936fd8000412624d36e09b7ec00024d37e6df7ec9bfec8012600936e00000012620936e49b7ecdbf60931269b704dbf64dff669bf36ffff7dff64dfb74049b704dbf60931049bf34dbf66dff6400934df9b7dfb26ffb30049b7fffbfffb26fdba024db826dfb0000824df9a6dfb36ffb37fd9a6fcdbefd937fd9b7eddbfffdfffffffedd076edc136fd937fd926fcd37ffdf7fd9bfedd0126df7fefffecdbf6edc936ffffffff6c83b76e09b7ec9bfec801269bffefbfecdff6edfb76fbff7fff64dfb76fdbb7ffffffffff7dbb705dbf64dff64dfb74dfff7dffffffb76fdbb704dbfffffffdbb7eddbf66dffffffbed9202edfb26ffb26fdba024dbeffffffdb37eddbf6edfffffffed9076edfb76ffffffdf7ffd976fd937fd937edd076edf7ffffffffff6edfb76fd937fff7fefb76fdbb7fd9bfefbffecb24009bfec9bf6c83b76e09b7fffffffb649dbb7ed9bfffbff7db2405dbfecdff7dfff659fb24dff64dfb641dbb705dbfffffffdfffeddbf6cdff64dfbed9fb2cdff66ffb66fdb2cfd92080006fdb20ed9202edfb26fffeffff6c90066ffb26fdf6cfd96480137fdb37ed967ec90464837ed9076c90176fd937fdf7fffb67ecb37fd937ed9076cb2464837ed9bf6c93b64823240000003b6480324009bfec9bf7db3f65920001bf6c83b659232410000dfb649db2411920001001db240192004dff64dfb659fb2c91920dfb641db2401920801001db24ed9200c90000800000000c9000080006fdb20ed9648c90400000ed9200c90400800000076c900648000400000000648000400037ed9076c90464820040076c900648000400000000648032400020000000000000020000000003b6480324100200000000324000200000000000019200010000000000000010000000001db240192000100000000192000100000000000000100008000000000000000000000000000000c900008000000000000008000000000000000000400000000000000000000000000000064800040000000000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4447 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4447 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [5, 8, 9, 11, 12, 15, 22, 25]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [29, 31, 32, 33, 34, 35, 36, 37]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [39, 40, 42, 43, 46, 49, 55, 82]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [85, 88, 89, 92, 99, 102, 106, 109]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [116, 119, 123, 126, 159, 162, 165, 166]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [168, 169, 170, 171, 172, 176, 179, 183]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [186, 193, 196, 200, 203, 230, 236, 250]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [253, 254, 256, 260, 263, 270, 273, 274]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [276, 277, 280, 290, 293, 294, 296, 297]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [300, 307, 310, 314, 316, 317, 318, 319]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [320, 324, 327, 331, 334, 340, 384, 387]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [391, 394, 401, 404, 408, 411, 418, 421]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [422, 424, 425, 428, 444, 455, 461, 464]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [468, 471, 478, 481, 485, 488, 498, 501]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [502, 505, 515, 521, 535, 538, 539, 541]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [544, 545, 547, 548, 551, 552, 553, 554]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [555, 556, 557, 558, 559, 561, 562, 565]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [575, 578, 579, 582, 585, 595, 598, 599]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [601, 602, 603, 604, 605, 609, 612, 616]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [619, 623, 624, 625, 626, 627, 629, 630]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [633, 636, 669, 672, 675, 676, 678, 679]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [681, 682, 686, 689, 693, 696, 703, 706]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [709, 710, 713]
theorem t22 : g22.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22]
#print axioms ok
end SevenProof.SerialCore173
