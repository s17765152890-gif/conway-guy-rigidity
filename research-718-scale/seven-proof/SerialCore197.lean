import MaskPilot
namespace SevenProof.SerialCore197
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 550, 581, 587, 590, 592, 593]
def d : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000004000040082580000000000000000000000000000004000000000000000000000000000020000000412c0000000000000000000000000000002000000000000000000000001000010020960209612cb7c00000000000000000001000010020960000000000000000008000000104b010020965be000000000000000000008000000104b0000000000000000004008258082584b2df4b2df5beffc000000000400004008258082584b2df000000000000000412c040082596fa584b2df7fe00000000020000000412c000082596f800000000000000209612cb7d2cb7d6fbff6fbff7ffff400010020960209612cb7d2cb7d6fbff00000000010020965be9612cb7dffb7d6fbffffa000000104b000020965be0012cb7dff800000000080104b2df5beffdbeffdffffdffffffffed0082584b2df4b2df5beffdbeffdffffd000040082584b2df7fedf5beffffeffdffffff68000082596f8004b2df7fe025beffffe8000000412c2596fbff7ffff7ffffffffffffffff7da412cb7d6fbff6fbff7ffff7ffffffffb40209612cb7d6fbffffbff7fffffffffffffbed200012cb7dff8096fbffffa0b7fffffda000020965beb7dfffffffffffffffffffffdffbed34965beffdffffdffffffffffffffffdf6904b2df5beffdffffffffffffffffffeffdf69a400025beffffe82dffffff682ffffefb480004b2df7fefffffffffffffffffff7fefb5f69a412df7ffffffffffffffff7ffff7fefb4d2596fbff7fffffffffffffffffffff7dafb4d2080000b7fffffda0bffffbed203ff7da69000096fbfffffffffffffdffbffffbed7da690d20805bffffffffdffffdffbedffbed7da6904b7dffffffffffffffffdffffdffbed34869040000002ffffefb480ffdf69a4003ed348200002dffffff7feffffefb5f6ffdf69a4348200400017ffff7fefb7fefb5f69a5f69a43482016fffffffff7ffff7fefb7fefb5f69a410020000000003ff7da69000fb4d2080001a410000000bffffbed7dbff7da690d2fb4d208010000000001ffbed7da697da690d2080d2080100005ffffdffbedffbed7da697da690d208000000000000003ed34820000690400000008000000000ffdf69a434bed348200406904000000000000001f69a4348203482004000040000000007fefb5f69a5f69a4348203482004000000000000000001a410000000200000000000000000000fb4d2080101a4100000002000000000000000000d2080100001000000000000000000007da690d2080d208010000100000000000000000000000080000000000000000000000000000006904000000080000000000000000000000000000400000000000000000000000000000034820040000400000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4496 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4496 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [13, 16, 18, 19, 20, 21, 22, 24]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [44, 50, 53, 55, 56, 58, 59, 60]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [61, 62, 63, 64, 65, 66, 67, 68]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [69, 70, 71, 72, 73, 75, 76, 78]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [81, 82, 84, 87, 93, 104, 181, 192]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [198, 201, 203, 209, 212, 214, 215, 218]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [220, 221, 223, 224, 225, 226, 227, 229]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [230, 232, 235, 241, 309, 329, 340, 346]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [349, 351, 352, 355, 357, 358, 360, 361]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [363, 366, 367, 369, 372, 378, 389, 477]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [483, 486, 488, 494, 497, 499, 500, 503]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [505, 506, 508, 509, 511, 512, 514, 515]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [516, 517, 518, 519, 520, 521, 522, 523]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [524, 525, 526, 527, 528, 529, 530, 531]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [532, 534, 537, 563, 566, 568, 569, 571]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [572, 574, 600, 603, 605, 606, 608, 609]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [610, 611, 612, 613, 614, 625, 631, 634]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [636, 637, 640, 642, 643, 645, 646, 647]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [648, 649, 650, 651, 652, 653, 654, 655]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [656, 657, 658, 659, 660, 662, 663, 665]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [668, 674]
theorem t20 : g20.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20]
#print axioms ok
end SevenProof.SerialCore197
