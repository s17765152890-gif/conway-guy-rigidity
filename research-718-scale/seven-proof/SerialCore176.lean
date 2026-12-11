import MaskPilot
namespace SevenProof.SerialCore176
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 581, 587, 590, 592, 593]
def d : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000040000000000000040082580000000000000000000000000000004000000000000000000200000000000000000412c0000000000000000000000000000002000100000000000000100209600000000000209612cb7c0000000001000000000000001002096000000000000000104b0000000000010020965be000000000080000000000000000104b082580000000000082584b2df00000080104b2df5beffc000040082580000000000082584b2df000000000040082596f80000040082584b2df7fe0000000412c0000000000000082596facb7c00000200412cb7d6fbff000412c2596fbff7ffff40209612cb7c00000000412cb7d6fbff0000100209612cb7dff800209612cb7d6fbffffa000020965be00000000008012cb7dffbeffc00104b0965beffdffffd20965beb7dffffffffed04b2df5beffc0000400965beffdffffd0082584b2df5beffffe904b2df5beffdffffff680004b2df7fe0000000412c25befffffffff482596fadf7ffffffffb4b2df7fefffffffff7da596fbff7ffff40209612df7ffffffffb412cb7d6fbff7fffffda596fbff7ffffffffbed200096fbffffa000020965beb7fffffffffed2cb7dffbffffffffdf696fbffffffffdffbed34b7dffffffffed04b2df5bffffffffff6965beffdffffffffefb4b7dffffffffeffdf69a40002dffffff680004b2df7fefffffffff7da5befffffffff7fefb4d2dffffffffffb5f69a416fffffffff7da596fbff7ffffffffbed2df7ffffffffbff7da696ffffffffffdafb4d2080000bffffbed200096fbffffffffdffbed34b7fffffdffbed7da6905bffffffffdf690d20805ffffdffbed34b7dffffffffeffdf69a5bffffffffdf6bed34825ffffffffefb4869040000000ffdf69a40002dffffff7fefb5f69a412ffffefb5f69a43482017ffff7fefb4d200400007fefb5f69a416fffffffff7dafb4d2097ffff7fefb4d21a410007fefbff7da690020000000000fb4d2080000bffffbed7da690d208003ff7da690d2080100001ffbed7da6904000000007da690d20805ffffdffbed3486904001ffbed7da6904008000007da6bed34820000000000000069040000000ffdf69a43482004000003ed34820040000000001f69a4348200000000000348200400007fefb5f69a41002000001f69a434820000000000034821a410000000000000000020000000000fb4d20801000000000001a410000000000000000d2080100000000000000100000000007da690d20800000000000d20801000000000000001000080000000000000000000000000000006904000000000000000008000000000000000000400000000000000000000000000000034820040000000000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4456 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4456 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [13, 16, 18, 19, 20, 21, 22, 23]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [24, 25, 26, 27, 28, 29, 30, 31]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [32, 33, 35, 36, 38, 41, 42, 44]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [47, 53, 64, 101, 107, 110, 112, 113]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [115, 118, 124, 161, 172, 178, 181, 183]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [184, 187, 189, 190, 192, 195, 238, 241]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [243, 249, 252, 254, 255, 258, 260, 261]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [263, 264, 265, 266, 267, 269, 272, 309]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [315, 318, 320, 321, 323, 326, 327, 329]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [332, 338, 349, 386, 392, 395, 397, 398]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [400, 403, 409, 446, 457, 463, 466, 468]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [469, 472, 474, 475, 477, 480, 523, 526]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [528, 534, 537, 539, 540, 543, 545, 546]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [548, 549, 551, 552, 554, 555, 556, 557]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [558, 559, 560, 561, 562, 563, 564, 565]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [566, 567, 568, 569, 571, 572, 574, 600]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [603, 605, 606, 608, 609, 610, 611, 612]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [613, 614, 615, 616, 617, 618, 619, 620]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [622, 623, 625, 628, 634, 671, 682, 688]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [691, 693, 694, 697, 699, 700, 702, 705]
theorem t19 : g19.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19]
#print axioms ok
end SevenProof.SerialCore176
