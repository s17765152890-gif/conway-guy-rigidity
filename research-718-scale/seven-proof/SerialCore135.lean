import MaskPilot
namespace SevenProof.SerialCore135
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 570, 581, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000010000000001000010020030000000000000000000000000000001000000000000000000080000000008000080100180000000000000000000000000000008000400000000040000400804c000400804c0801c01801c000000000400000000040000400820c000000020000200402600020040260400e00c00e0000000002000000000200012004106201300010020130201702613720170260770600f00e0160001002013000100209302087106987008010098100b81309b900381303b8300780700b000080100980048010498904f8835c3984dc805c0985dc985fc9b9dd981fc1b83dc380780b04d0805c09a4dc825c49a7dc1ae3cc3ee580e04c2ee4c0fe4dceecc09e1dc1ee1c03c058268402e04d26e413e24d7ee6d77e61ff2ee776617f26e7f66e7fe6ecf7ee0ff0ee1f72c17c269772697f26ff7663ff36fbf70ff9f73fb34279773fb3727f7767bf706f8f70fb9603e134bb9343f937fbbb1ff9b7ffbbffdfb9ff9bb3dbb9ff9bb3ffbb3ffbbb7dfb87fcbb9fd9a5fc9b9fd9bfffdbffddb9ffdffefdcbfdfd9eddc9bdfd9ffdd9bffddbefdc3fe7dcfecd09e4dcfecdf9fedffeefcffeffffeedfefecffeecdefecffeeedffeedffeefff7ee7fe6ecf66e7fe6fcff6effffefff7eefff6ff7f66fff66f7f66ffff6fff76efff7ffbf72ff3f67b2726f37e7fa77efff7ffbb77ffb7fffb37f7b37ffb37f7fb7ffbbf7ffbffffbb7f9fb3ff3b379bb3ff3bf7ffbbffdbbffdbbbff9bfbd9bbff9bfbfdbbffffbff9fbbffdbfcfd9bf9d93c859bf9df3fe1dfbeddffecddffcdfdec9ddbcdfdfe9dfbffdffceddffedfffecdfcec9fd2cdfcee9ff0efdf6eeffe6effe6ecffceede6ecffcefdffeefff6cffc6eeff64fe164ee9643e034ef8778fb077ef3777f2766fe774f2166fe77cff877efb67fe3377fb27f4b2774b21f41a77c3b87f83bf79bb3ff3b37f3b27f433773ba7fc33f75b3bf5923e413b25903a010b20d01e01c3bc1dc3c819bb9d93f8193ba190380d3be19e3ac1df2c91d209d92c81d008590680f00e1de0ec1fc0cddcec9fd0c9dd0c81d009d90ce1d608f9048c904009000c804008000680700f0060ee0640e004ec8640e8040c804008070cb04708206482004000640200400034038078030770320740276432074020640200400064023041002400020000000002000000000380180380103201002000320100200002000000018208010000100000000010000000001c00c01c0081900801000190080100001000000000100008000000000000000000000000000000c004008000080000000008000000000000000000400000000000000000000000000000060020040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4401 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4401 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [2, 3, 5, 6, 9, 14, 15, 18]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [25, 26, 35, 37, 38, 42, 49, 62]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [75, 79, 82, 86, 99, 102, 119, 122]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [123, 126, 134, 139, 142, 143, 146, 159]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [162, 163, 166, 174, 183, 186, 199, 203]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [210, 223, 243, 247, 250, 259, 260, 267]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [270, 271, 282, 283, 287, 290, 291, 294]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [299, 300, 303, 307, 310, 311, 322, 323]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [327, 334, 347, 351, 364, 367, 371, 384]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [387, 391, 395, 407, 408, 411, 419, 424]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [427, 428, 431, 435, 447, 448, 451, 459]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [468, 471, 475, 495, 507, 508, 515, 519]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [532, 535, 544, 545, 552, 555, 556, 559]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [567, 568, 572, 575, 576, 578, 579, 584]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [585, 588, 589, 595, 596, 599, 607, 608]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [612, 618, 619, 629, 630, 631, 632, 636]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [643, 649, 652, 656, 669, 672, 673, 676]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [680, 692, 693, 696, 704, 709, 712, 713]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [715, 716]
theorem t18 : g18.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18]
#print axioms ok
end SevenProof.SerialCore135
