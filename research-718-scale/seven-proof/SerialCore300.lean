import MaskPilot
namespace SevenProof.SerialCore300
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 550, 570, 581, 590, 592, 593]
def d : Nat := 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000400004008058000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000100000000010000100201600010020160201602c17c000000000100000000010000100201600000000000000000000000000000010000000000000000000000000000000004000040080580004008058080580b05f080580b05f4b05f0be1fc000040080580004008058080580b05f000000000040000000004000040080580000000000000000000001000010020160201602c17c201602c17c2c17c2f97f2c17d2fb7f6f87f0fe1f60201602c17c201602c17d2c17c2f87f0000100201600010020160201602c17c00000000000000004008058080580b05f0b05f0be5fcb05f0be5fcbe5fcbfdfdbe9fdbfbfdff87f8fb0df0b05f0be5fcb05f4bedfdbe1fc3f87d8080580b05f080580b05f0b05f0be1fc0000000000100201602c17c2c17c2f97f2f97f2ff7f6f87f2ff7f6fe7fefeff7fedfffeffffec7fc6f97f2f97f2ff7f6fa7f6feff7fe1fe3ec37c2c17c2f97f2c17c2f97f2f87f0fe1f40000000080580b05f0be5fcbe1fcbfdfdbf9ffbfbfd3f97fbfbffffb7fffbffffbffffbfffdbe3fcbfdfdbf9ffbfbfdffb7fffbffffb1ff1be5fcbe5fcbfdfdbe1fcbf9fd3f87f0fa0d000000402c17c2f87f2fe7f4fe5fefeffcfedfdfe9fe3edfffeffffeffffeffff6ffffefeff4fe5fefeffffedfffeffffeffffeffff6f8ff2ff7f6fe7fefeff4fe5fcfe9fc3e87d0680400000160be1fc3f97f3fa7f0fb7f7fa7f4fa7f4fb1ff1bffffbfffdbff7fbfbff3fb7f7fa7f8fb7fffbffffbffffbfffdbffffbfbfd3f97fbfbff3fb7f7fa7f0fa7f4fa1f41a03402000000005f0fe1fc3e9fd3e87d069fd3e87d0687d86f8ff0ffdfefedfcbedfdfe9fd3e9fd3ec7fc6ffffeffff6ffdfefeffcfedfdfe9fc3edfdfe9fd3e9fd3e87d0687d0680d00801000000000007f0fa1f41a1f41a034021f41a03402037c3f87f0fb7f6fa5f41a7f4fa1f41a1f61be3fc3ff7fbfb7f2fb7f7fa7f4fa7f4fa1f41a7f4fa1f41a1f41a034020340200400000000000000007d0680d0080d008010000d0080100001fc3e87d0697d0680d0087d0680d0080df0fe1fc3edfdbe97d069fd3e87d0687d0680d0087d0680d0080d0080100001000000000000000000000034020040000400000000040000000001f41a0340203402004000340200400007f0fa1f41a5f41a034021f41a03402034020040003402004000040000000000000000000000000000000010000000000000000000000000000000d0080100001000000000100000000007d0680d0080d008010000d00801000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000034020040000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4704 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4704 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [4, 5, 7, 16, 24, 44, 47, 64]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [84, 104, 121, 124, 130, 131, 132, 141]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [142, 144, 153, 161, 164, 172, 173, 184]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [192, 201, 203, 204, 212, 213, 215, 223]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [224, 232, 234, 235, 243, 244, 245, 246]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [252, 254, 255, 256, 257, 263, 265, 266]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [267, 268, 269, 272, 274, 275, 276, 277]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [278, 279, 280, 281, 283, 284, 286, 287]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [288, 289, 290, 291, 292, 293, 294, 295]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [296, 297, 298, 299, 300, 301, 302, 303]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [304, 305, 306, 307, 309, 312, 313, 314]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [315, 316, 318, 324, 325, 326, 327, 335]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [336, 337, 338, 346, 347, 349, 357, 358]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [366, 368, 369, 377, 378, 379, 380, 386]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [389, 397, 406, 408, 409, 417, 419, 420]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [426, 428, 429, 437, 439, 440, 446, 449]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [450, 451, 461, 462, 463, 466, 486, 503]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [506, 517, 526, 534, 545, 546, 554, 557]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [565, 574, 576, 577, 586, 588, 597, 614]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [634, 654, 671, 674, 694, 702, 711, 713]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [714]
theorem t20 : g20.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20]
#print axioms ok
end SevenProof.SerialCore300
