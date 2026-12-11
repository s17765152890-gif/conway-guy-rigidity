import MaskPilot
namespace SevenProof.SerialCore226
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 550, 570, 590, 592, 593]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000400000000040000400005800000000000000000000000000000040000000000000000000000000000000000004000000000000000000200000000020000200012c000000010000100001600010000160201600017c00000000010000000001000010000160000000000000001000000000100001000096000000008000080000b000080004b0104b0005be004000058080580005f080580805f4b05f0001fc000040000580004000058080584005f00000400004000058000400025800258002df00200002c0402c0012f8412c0416fa596f8017fe01602017c2c17c2017f2c17d2c17f6f87f0001f60201600017c201612017d2c17d6007f0000160001600097c0096000b7d00b7c00bff00b0100be164be105bf965be965ffb7dff805ffb05f0b05fcbe5fcb05fdbe9fdbe1fdff87d8080df0b05f4805fcb05f5b05fdbe1fdf007d80005f0025f002dfc02df402ffd82ffc02ffd82f8592fe5f6fe597fedf7fedf7feffffec17f6f87f2f97f6fe7f6fa7f7fedf7fe1f7fec37c2c17f2f97f6c17f6f87f7f87f7fe1f7f0037c0097f00b7f00bff60bff60bff7cbff60bfb7c3f97dbfb7fffb7dffbffffbffffbfffdbe1fdbf97dbf9fdffb7dffb7dffbffffb0dfdbe1fcbe5fdbf9fdfe1fdff87dff87dffa0dfd005fc02dfd82ffd82ffdf0ffdf2ffdfcfedf0fedfc3edfffeffffeffffeffdf6ffff6fedf4fe5f6fedfffedf7feffffeffffeffff6f87f6fe1f6fe7f7fe9f7fe1f7fe837fe837f6807f4017f60bff7c3ff7c3ff7f0ff7f3fb7f4fa7f0fb7f61bffffbff7dbff7dbff7f3fb7d3fb7f0fb7fffbffffbffffbff7dbfffdbfb7d3f87dbfa0dffa7dffa0dffa0dffa01fda01fd2007d801fdf0ffdfc3fdfc3edfd06dfd3e9fd0687d86ffdf0ffdf6ffdfcbedfcfedfd3e9fc3edfd06ffffeffdf6ffdf6ffd34fedf4fe9343e837fe807fe837fe805f6807f6801f4801f400037c01f7f0fb7f41b5f41a7f4025f41a1f602037c3ff7f0fb7f2fb7f41a7f4fa7f41a1f41bff403ff7dbff4d2fb4d3fb410fa4d0fa0101a01ffa007da017da000d2007d2000d0000d00001fc00d7d0697d0090d0087d0000d0080df0001fc3edfd0697d069fd0087d0687d0080d00ffd003ed34bed04069043e900068040680000801f680034800348000400034000040000400001f4004340203400004000340000400007f0001f41a5f402034021f400034020340000400fb4001a4101a400020001a000020000200000000d200010000100000000010000000000000000d0000100001000000000100000000007d0000d0080d000010000d00001000010000000069000080000800000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000034000040000400000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4556 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4556 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [4, 5, 7, 13, 16, 24, 27, 44]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [47, 53, 64, 84, 104, 121, 124, 130]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [131, 132, 133, 141, 144, 152, 153, 154]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [155, 161, 164, 172, 173, 181, 192, 194]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [195, 201, 212, 213, 214, 215, 221, 232]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [234, 235, 236, 237, 238, 241, 252, 254]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [255, 256, 257, 258, 261, 269, 272, 274]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [275, 276, 277, 278, 279, 280, 281, 289]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [291, 292, 293, 294, 295, 296, 297, 298]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [299, 301, 309, 312, 313, 314, 315, 316]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [318, 329, 335, 336, 337, 338, 349, 355]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [356, 357, 358, 369, 377, 378, 379, 380]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [389, 397, 398, 406, 409, 417, 419, 420]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [426, 428, 429, 437, 438, 439, 440, 446]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [449, 457, 460, 461, 462, 463, 466, 486]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [497, 503, 506, 517, 523, 526, 537, 545]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [546, 554, 557, 563, 565, 566, 574, 577]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [585, 586, 588, 597, 614, 634, 654, 665]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [671, 674, 691, 694, 702, 705, 711, 713]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [714]
theorem t19 : g19.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19]
#print axioms ok
end SevenProof.SerialCore226
