import MaskPilot
namespace SevenProof.SerialCore152
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 581, 590, 592, 593]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000010000000001000010020160000000000000000000000000000001000000000000000000080000000008000000100b0000000000000000000000000000000800040000000004000040080580004008058080580b05f00000000004000000000400004008258000000020000000402c000000402c040080582f8000000000200000000020001000412c201600010020160201602c17c201602c17d2c17c2f87f0000100201600010020960201612cb7c0000100b010020160be10020160be9602c17c3f8000000100b000400104b0805a0965beb05f080580b05f0b05f0be5fcb05f4be9fdbe1fc3f87d8080580b25f080584b2df4b0df5beffc0080582f8580b05f2fe580b05f4fedf0be1fc3ec000080592fa01682596fac17f2df7fef97f2c17c2f87f2f97f2fe7f6fa7f6fedf7fe1fe3ec37c2c17d2fb7f2c37d6fbff6faff7ffff602c17c3f97c2f97f3fb7c2fb7f6fbff0fe1f61be0002c97dbfb05fcb7dffbe1ffbffffbf9fdbe1fcbf97dbf9ffbfb7dffb7fffbffffb1ff1be1fcbedfdbfffdbebfdffffdffbfffffedf0be5fcbedfcbfdfdbeffcbfbfdffffd0fb0df0fe004bedfffef87feffffefe5ffffffefedf4fe5fefedfffedfffeffffeffffeffff6f8ff0fe5f6fefffffff7feffffeffffeffff6fa7f2ff7f6ffff6feff7ffff4feffffffb406f87f0fb016ffffffbf97ffff7fbfb7fffb7f7fa7f2fb7fffbffffbffffbff7ffffffbfb7d3f87f8fb7fffbffffbffffbfffdbfffdbfbfd3f97dbfbffffffd3fbffffbff0fbfffdbe9003f87d86f85ffffdfefe9ffbedfdfe9fdbe9fd3e87dbfffffeffdffffdfebedfffedfdbe9fc3ec7fc6ffffeffff6ffdf6feffcfedf4fe9fc3edfcfeffffeffc3effdf69fd06fedf49a0003ec37c3f87fefb7f6fa1f6fe7f4fa1f4fe1f41a037ffff7fafb7fefb5f61a7f6fa5f41a1f61be3fc3ff7dbfb7f2fb7f3fa7f4fa7f0fa1f41a7f4fbff7da7f41afb4d20b402fa4d0080001be1fc3e87dbf97d0680d3fa7d0680d0fa0d00801ffbed7d8697da690d0087d2680d0080df0fe1fc3edfcbe97d069fd3e87d0687d0680d0087d06bed3482d008690400100068040000000fe1f41a034be834020043e834020040680400001f69a4340203482004000340200400007f0fa1f41a5f41a034021f41a034020340200400034021a410004000200000000020000000000fa0d0080101a010000001a010000000200000000d2080100001000000000100000000007d0680d0080d008010000d00801000010000000001000080000000000000000000000000000006804000000080000000008000000000000000000400000000000000000000000000000034020040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4419 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4419 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [4, 5, 6, 7, 13, 16, 17, 18]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [19, 20, 21, 22, 24, 27, 53, 61]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [62, 64, 84, 93, 101, 104, 121, 124]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [132, 141, 143, 144, 152, 153, 155, 161]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [164, 181, 201, 221, 232, 261, 269, 272]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [278, 280, 281, 289, 290, 291, 292, 301]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [302, 303, 309, 312, 329, 349, 369, 386]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [389, 406, 409, 417, 426, 428, 429, 437]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [438, 440, 446, 449, 457, 486, 488, 489]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [497, 517, 528, 529, 530, 531, 537, 554]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [557, 563, 565, 566, 568, 569, 571, 572]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [573, 574, 575, 576, 577, 585, 586, 588]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [597, 598, 599, 600, 603, 609, 610, 611]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [612, 614, 634, 643, 651, 653, 654, 665]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [671, 674, 682, 691, 693, 694, 702, 705]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [711, 713, 714]
theorem t15 : g15.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15]
#print axioms ok
end SevenProof.SerialCore152
