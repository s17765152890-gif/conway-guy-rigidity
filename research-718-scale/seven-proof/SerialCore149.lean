import MaskPilot
namespace SevenProof.SerialCore149
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 581, 587, 592, 593]
def d : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000040000000004000040082180000000000000000000000000000004000000000000000000200000000020000000410c0000000000000000000000000000002000100000000010000100209600010020860208610c31c0000000001000000000100001002086000000008000000104b00000010430100208618e0000000000800000000080004001043082580004008218082584b2df082184b0d7430c718e38c00004008258000400821808218432c700000410c040082596f840082586ba18430c71c60000000412c001000410c2086821963acb7c208612c35d2cb7d6fbff0c35d6fafb638e71c71860209612cb7c208610c35d0c31d67be30020961ae9612cb7dff8612cb7d7db1c638e38c3000020965be821a08618eb0d7cb3df5beffc30d75bebedbeffdfffedaebfdfff7df1ce38c30d74b2df5beffc30c758ebed8ebbdf7fe184b2df5f6df5beffff6d75befffbef8c71c618638004b2df7fec35f0c75d6fafbefbff7fffb6baff7ffdf7fffffffdf5f7ffff6fbff1c71c63afb6fbff7fffb63aef7d7df7d7fbfffdb5d6fbffefbff7ffffefafb7ffff7dff8e30c31c718096fbfffdbebefaebfdfff7dffffffff7d7dfffffbfffdffffdbebefffffdfffed8e39c75f7dffffffdf7d75fefffbeffdfffffbebedffffdfffefffffdf5f7ffdfeffff68618e38e30c2dfffeff7ffdf5f7ffffeffff7ffff6fafbfffff7fefbffeff5d7df7ffffff7df5c738e36ffff7ffffefafb7ffff7fffbfffff7d7dffffffff7dfff7faebefafb7fffbed2031c718618e3ff7dffffdbebefffffdffbefffbed75b7fffbfd7df7d7deeb8dbfffdffbedbeb8c71c71ffbedffffdf5f7fffffffdf7ffdfebadbfffdffbefbebed75c61f586ffdf69a40038c30c71c63efbffefb5d6dfffefb5f6df5f69a430ffdf7bae36fae35c6187fefb5f69a5d618638e71f7dfff7faeb6ffff7fefb6fafb5d6187fefb5f79a7d61ae30c20b082fb4d20800018638e38c71b7d7da690c3ff7da690d2eb0d208018fbcd71861758610c2087da690d2080c31c71ce38dbebed75861ffbed7da69758690c2087da6b8d3082c208610400100069040000000c71c618430bac34820043ed34820040610400001c698430820308200400034820040000638e31c6185d61a430821f69a4348203082004000348218410004000200000000020000000000e30c20801018410000001a410000000200000000c208010000100000000010000000000718610c2080c208010000d20801000010000000001000080000000000000000000000000000006104000000080000000008000000000000000000400000000000000000000000000000030820040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4416 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4416 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [2, 3, 4, 8, 9, 10, 13, 14]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [15, 16, 19, 20, 21, 22, 24, 27]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [44, 53, 67, 73, 75, 81, 104, 121]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [141, 144, 150, 152, 158, 181, 192, 198]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [212, 221, 223, 227, 229, 235, 241, 269]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [275, 281, 283, 287, 288, 289, 293, 294]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [298, 299, 300, 304, 305, 306, 309, 312]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [329, 352, 358, 360, 366, 369, 389, 406]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [429, 435, 437, 443, 477, 483, 497, 506]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [508, 512, 514, 520, 526, 528, 534, 537]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [554, 560, 563, 565, 566, 568, 569, 571]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [572, 573, 574, 577, 578, 579, 583, 584]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [585, 589, 591, 595, 596, 597, 600, 601]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [602, 603, 606, 607, 608, 612, 613, 614]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [625, 631, 651, 654, 660, 662, 668, 691]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [702, 708]
theorem t15 : g15.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15]
#print axioms ok
end SevenProof.SerialCore149
