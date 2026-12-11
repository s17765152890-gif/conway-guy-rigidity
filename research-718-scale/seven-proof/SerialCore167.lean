import MaskPilot
namespace SevenProof.SerialCore167
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 570, 581, 590, 592, 593]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000010000000000000010020160000000000000000000000000000001000000000000000000080000000000000080100b0000000000000000000000000000000800040000000000000040080580000000040080580b05f00000000004000000000000004008258000000000000200402c00000000200402c0582f8000000000200000000000000200412c201600000000100201602c17c00100201612c17c2f87f0000100201600000000100209612cb7c000000080100b0160be00000100b0960be17c3f8000080100b00000000080104b0965beb05f00040080580b05f0be1fc80584b0df5be1fc3f87d0080580b05f00040082584b2df5beffc0000402c0582f85f0fe40082586fadf0fe1fc3e80402c0582f800000412c2596fadf7fef87f201602c17c2f87f2fe5f6c37d6faff7fe1fc3e83602c17c2f87f201612cb7d6fbff7ffff4020160be17c3f97f2fb612cb7d7fbff0fe1f41b0160be17c3f80020965beb7dffbffffbf97db05f0be1fc3f97fbfb6dbebfdffbffffa1fc1b05f0be1fc3f97db0df5beffdfffffffbed80b05f0fe1fcbfdfdb6df5beffdffffd0fa0d82f85f0fe1fc3e804b2df7fefffffffdfefedb6f87f0fe1fcbedfffedf7feffffeffdf6c1fc2f87f0fe1fc3edb6faff7ffffffeffff6db7c2f87f0fe5f6ffff6fbff7ffffffefb406c17c3f87f0fe1f41b016fbfffffff7fefb7fffb7d3f87f0fa1f6db7fffbfffffff7fafb6dbe1fc3f87f0fa1fc1b7dffbffffbff7dbfffdbe9fc3f87f0fb6dbfbfdfffffffbff7da6900be1fc3f87d0fa0d82f85ffffdffbed7db6dfdfe9fc3f87d0680dbefffffffdffbed7d86df4fe1fc3e87d06c1fc2ffffeffdfebedb6feff4fe1fc3e87d06df4feffffeffdf6bed3482000fe1f43e83406c17c3f87feff5f69a436fa7f4fe1f43e83402017ffff7fefb5f69a434027f0fa1f41a0360be1fc3ff7fafb5f61b7d3fa7f0fa1f41a034027f0fbff7dafb4d21a41000000fa0d01a0100be1fc3f87dafb0d208013f87d0fa0d01a0100001ffbed7da690d208010007d0680d00805f0fe1fc3ed7d8690d009fc3e87d0680d008010007d06bed34869040080000000068040080000fe1f43e83486804000003e834068040080000001f69a4348200400000000340200400007f0fa1f41a43402004001f41a034020040000000034021a410020000000000000020000000000fa0d01a01002000000001a010020000000000000d2080100000000000000100000000007d0680d00801000000000d00801000000000000001000080000000000000000000000000000006804008000000000000008000000000000000000400000000000000000000000000000034020040000000000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4439 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4439 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [4, 5, 6, 7, 15, 16, 17, 18]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [24, 26, 27, 28, 29, 30, 33, 36]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [37, 38, 39, 40, 41, 42, 44, 47]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [53, 84, 95, 101, 104, 121, 124, 130]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [132, 133, 141, 142, 143, 144, 152, 153]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [154, 155, 161, 163, 164, 165, 166, 172]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [175, 178, 181, 184, 201, 232, 241, 243]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [249, 252, 255, 258, 261, 267, 268, 269]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [270, 278, 279, 280, 281, 289, 290, 291]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [292, 300, 301, 302, 303, 309, 311, 312]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [313, 314, 322, 323, 324, 325, 326, 329]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [332, 338, 349, 369, 380, 386, 389, 406]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [409, 415, 417, 418, 426, 427, 428, 429]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [437, 438, 439, 440, 448, 449, 450, 451]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [457, 460, 463, 466, 469, 477, 486, 517]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [528, 534, 537, 539, 540, 543, 545, 546]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [548, 549, 551, 552, 553, 554, 555, 557]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [563, 564, 565, 566, 574, 575, 576, 577]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [585, 586, 588, 596, 597, 598, 599, 605]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [607, 608, 609, 610, 611, 614, 617, 618]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [619, 620, 621, 623, 629, 630, 631, 632]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [634, 654, 665, 671, 674, 676, 682, 685]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [688, 691, 694, 702, 711, 713, 714]
theorem t22 : g22.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22]
#print axioms ok
end SevenProof.SerialCore167
