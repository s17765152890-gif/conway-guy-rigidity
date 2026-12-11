import MaskPilot
namespace SevenProof.SerialCore169
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 570, 581, 590, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000010000000000000010020130000000000000000000000000000001000000000000000000080000000000000080100980000000000000000000000000000008000400000000000000400804c00000000400805c0984dc000000000400000000000000400824c000000000000200402600000000200402e04c26e0000000002000000000000002004126201300000000100201702613700100201712617f26e37600010020130000000010020971269b7000000080100b81309b80000100b8930bf9371bb000080100980000000080104b8935db984dc00400805c0985fc9b8dd805c498dfcdb9ff9bb1d90805c0984dc00400825c49affcdbefd8000402e04c2fe4dc6ec00825c6fe6dcffcdd8ec8402e04c26e00000412e24d7fe6dffeee37601702617f26e7fe6ec76e37f76e7ff7ecffcec9742617f26e376017126bff36ffff7fff6420170bf9373ff3763b7126bff3ffbf67fe764ba130bf9371bb0020935ff9b7fffbfffbbb1db85fc9b9ff9bb3ffbb35ff9ffffbbfffb27f4ba5fc9b9ff9bb1d98dfddbfffdffffffbedd0985fcffcdd9ffdd9affcdbfffdfffd93fa5d2fe4dcffcdd8ec849aedfffeffffffdffeecc6fe7fe6ecffcecdffeedfffefffeefff6e97f26e7fe6ecffcecd76e7ffffffffeffff6eb7f26e7fe7fe766fff76ffff7fffffffb642e9373ff3767fe764ba136ffffffff7fffb77ffb373ff3ff3b27f6bb7fffbfffffffff3b759b9ff9bb3ff3b27f4bb7ffbbfffbfffdbbffd9b9ff9bb3ff3fb19bbffdffffffbfffdbac909b8dd9ff9d93fa5d2fe4dfffdfffed9ffacddffcdd9ff9fd0c85dbeffffffdfffeddfd8cdc6ecffcec9fd2e97f26fffeeffffcffd66effe6ecffcec9fd0edc6eefffeffff6cffd6482006ec764fe8642e9373ff37effe7feb2476e3767fe764fe87402137fff7fffb67feb247403763b27f4321749b9ff9bf7ff3b77f63b71bb3ff3b27f43207403763bbffdb3ff5923a41000003b21903a0109b8dd9ff9db3fb1d20801bb1d93fa1903a010000dfbed9ffac91d20801001d90c81d0084dc6ecffced9fd8c91d00dd8ec9fd0c81d00801001d90cedd648e90400800000000c8040080006ec764fe8648e80400000ec8640e80400800000076cb2474820040000000064020040003763b27f4324740200400764320740200400000000640232410020000000000000020000000003b21903a0100200000000320100200000000000019208010000000000000010000000001d90c81d0080100000000190080100000000000000100008000000000000000000000000000000c804008000000000000008000000000000000000400000000000000000000000000000064020040000000000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4441 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4441 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [2, 5, 6, 17, 18, 22, 25, 26]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [28, 29, 31, 35, 37, 38, 39, 40]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [42, 43, 46, 49, 82, 99, 102, 106]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [119, 122, 123, 126, 130, 131, 142, 143]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [154, 155, 159, 162, 163, 165, 166, 174]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [177, 179, 183, 186, 203, 242, 243, 247]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [250, 254, 256, 259, 260, 263, 267, 268]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [279, 280, 283, 287, 290, 291, 302, 303]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [307, 310, 311, 313, 314, 322, 324, 325]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [327, 331, 334, 347, 351, 367, 384, 387]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [391, 404, 407, 408, 411, 415, 416, 427]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [428, 431, 435, 438, 439, 450, 451, 459]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [462, 463, 464, 467, 468, 471, 475, 488]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [515, 532, 535, 539, 541, 544, 545, 547]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [548, 551, 552, 553, 555, 556, 559, 563]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [564, 565, 568, 572, 575, 576, 588, 595]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [596, 598, 599, 607, 609, 610, 612, 616]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [618, 619, 621, 629, 630, 632, 633, 636]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [652, 669, 672, 675, 676, 687, 689, 692]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [693, 696, 700, 712, 713, 716]
theorem t19 : g19.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19]
#print axioms ok
end SevenProof.SerialCore169
