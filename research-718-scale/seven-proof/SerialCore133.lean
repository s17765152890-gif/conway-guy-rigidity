import MaskPilot
namespace SevenProof.SerialCore133
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 570, 581, 592, 593]
def d : Nat := 0x40000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000001000000000100001002006000000000000000000000000000000100000000000000000008000000000800008010030000000000000000000000000000000800040000000004000040080580004008058080180300700000000004000000000400004008218000000020000200402c000200402c0400c018038000000000200000000020001200410c201600010020160201602c17c201602c07d0c01c038030000100201600010020960208610cb1c0080100b0100b0160be100301603e8600e01c018000080100b000480104b0905b08658eb05f080580b05f0b05f0be1fcb01f43e87d8e01c018058080580b25f082584b2df432c758ef8c00c0582f8580f85f0fe580ba1f43ec700e00c02c0402c0592fa416c2596fad97fac77c6f87f2c17c2f87f2f87f2fe5f6fa1f63ec77c601e02c17c2c97d2fb7f2c37d6fbff63be77c7f9602e17c3f97c2f97f2fb7d0fb1f63be30070160be1643e97dbfb61feb7dffbfdffbe3fcbf97dbe1fcbf97dbf97fbfb7dffb1ff1be3fcb05f0be1fcbedfdbfffdbebfdffffdf1be7fcbedf0be5fcbedfcbfdfdbeffd8ff9df1fe180b85f0fe1f6bedfffeff5feffffefedf5fe5fefedf4fe5fefedfffedfffeffffef8ff0fe5f6f87f0ff5f6feffffeff7feffff6faff2ff7f6fa7f2ff7f6ffff6feff7ffff7c6f8ff0fa1c2f87f8fb1f7ffff7fbfb7fffb7f7fa7f2fb7f7fa7fafb7fffbff7fbffffbfb7d7f87f0fb7d3f87f8fbffffbfffdbfffdbfbfd3f97dbfbfd3fd7dbfbffffbfd7fbfffdbeb7c3f87d0e80c3fc7dcff8dffbedfdfe9fdbe9fd3e87dbe9ff3ec7dffffdfebedfffedfdbe9fc3e87d069fe3ec7fc6ffdf6feff4fedf4fe9fc3edf4fe9fe3effdfeffdf6bfc36fedf4be1343e834070063ee37c6f85f6fa7f4fa1f4fe1f43a034ff1f73ee37fefb5f61a7f6fa5f49a1f41a03c031f71be37c2fb7d3fa7f0fa7f0fa1f41a7f0fb1f71aff4dafb4d21b412fa4d01a0101a018038071be17c2e80d3f87d0f80d0fa0d018018fb8d71a617da690d2087d2680d0080d00c01c038df0be17c069fc3e87d0687d0680d0087d06b8d3086d048690400900068040080000c01c038030be034060043e834068040680400801c698430820348200400034020040000600e01c0185f01a034021f41a0340203402004000340218410024000200000000020000000000e00c0180101a010020001a010020000200000000c208010000100000000010000000000700600c0080d008010000d00801000010000000001000080000000000000000000000000000006004008000080000000008000000000000000000400000000000000000000000000000030020040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4399 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4399 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [2, 3, 4, 5, 7, 13, 14, 15]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [16, 25, 26, 27, 33, 36, 37, 38]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [44, 64, 73, 81, 84, 101, 104, 112]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [121, 123, 124, 132, 133, 135, 141, 144]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [152, 161, 163, 164, 173, 175, 181, 184]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [201, 212, 221, 241, 249, 252, 258, 260]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [269, 270, 271, 272, 280, 281, 282, 283]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [289, 292, 298, 300, 301, 309, 310, 311]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [312, 321, 322, 323, 329, 349, 366, 369]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [386, 389, 397, 406, 408, 409, 417, 418]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [420, 426, 429, 437, 446, 448, 449, 458]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [460, 466, 469, 477, 497, 506, 508, 517]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [534, 537, 543, 545, 548, 554, 555, 556]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [557, 565, 566, 567, 568, 574, 576, 577]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [578, 579, 583, 585, 586, 588, 589, 591]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [595, 596, 597, 606, 607, 608, 614, 618]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [619, 629, 630, 631, 634, 645, 651, 654]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [662, 671, 673, 674, 682, 685, 691, 693]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [694, 702, 704, 705, 711, 713, 714, 715]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [716]
theorem t19 : g19.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19]
#print axioms ok
end SevenProof.SerialCore133
