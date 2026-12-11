import MaskPilot
namespace SevenProof.SerialCore142
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 570, 590, 592, 593]
def d : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000040000000004000040000580000000000000000000000000000004000000000000000000200000000020000200002c0000000000000000000000000000002000100000000010000100001600010000160001600017c0000000001000000000100001000096000000008000080000b000080000b0100b0000be000000000080000000008000480004b000580004000058000580005f000580805f4005f0001fc00004000058000400025800258002df00200002c0402c0002f8402c0402fa582f8000fe0000200002c001200012c0016c0016f8017c001602017c0017c2017f2017d2c17f6007f0001f60001600097c0096000b7d00b7c00bff00b0100be160be100bf960be960bfb7c3f8000fb0000b0004be005b0005be805fe005ff805fc805f0b05fc805fcb05fdb05fdbe1fdf007d8000df0025f002dfc02df402ffd82ffc02ffd82f8582fe5f2fe582fedf0fedf0feffc3ec0006f8012f8016fe017fa017fec17fe017fec17f6c17f2f97f6c17f6f87f7f87f7fe1f7f0037c0097f00b7f00bff60bff60bff7cbff60bfb7c3f97cbfb7f3fb7c3fbff0fbff0fbff41be004bf805bf805ffb05ffb05ffbe5ffb05fdbe1fdbe5fdbf9fdfe1fdff87dff87dffa0dfd005fc02dfd82ffd82ffdf0ffdf2ffdfcfedf0fedfc3edfcfeffd3effc3effd06ffd06fed00fe016fec17fec17fef87fef97fefe7f6f87f6fe1f6fe7f7fe9f7fe1f7fe837fe837f6807f4017f60bff7c3ff7c3ff7f0ff7f3fb7f4fb7f0fb7f41bff4fbff41bff41bff403fb403fa400fb05ffbe1ffbe1ffbf87dbf9fdbfa7d3f87dbfa0dffa7dffa0dffa0dffa01fda01fd2007d801fdf0ffdfc3fdfc3edfd06dfd3e9fd06dfd06ffd00ffd06ffd00bfd00fed003e9003ec0006f87fefe1f6fe1f6fe834fe9f4fe8343e837fe807fe837fe805f6807f6801f4801f600037c01f7f0fb7f41b7f41a7f4027f41a1f4027f403ff400ff402fb4001b400fa4001a0001be0003f87dbfa0d2fa0d3fa010fa0d0fa0101a01ffa007da017da000d2007d2000d0000df0001fc00dfd0697d009fd0087d0007d0080d0007d003ed0006d000690000900068000080000fe0003e834be804068043e800068040680000801f6800348003480004000340000400007f0001f4005f402034001f400034000340000400034001a400024000200000000020000000000fa0001a0101a000020001a000020000200000000d2000100001000000000100000000007d0000d0000d000010000d00001000010000000001000080000000000000000000000000000006800008000080000000008000000000000000000400000000000000000000000000000034000040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4408 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4408 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [4, 5, 6, 7, 8, 9, 10, 11]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [13, 16, 24, 27, 28, 29, 30, 31]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [33, 44, 47, 48, 49, 50, 51, 53]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [64, 70, 71, 72, 73, 84, 90, 91]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [93, 104, 112, 113, 121, 124, 130, 131]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [132, 133, 141, 144, 152, 153, 154, 155]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [161, 164, 172, 173, 181, 192, 194, 195]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [201, 212, 213, 214, 215, 221, 232, 234]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [235, 236, 237, 238, 241, 252, 254, 255]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [256, 257, 258, 261, 269, 272, 274, 275]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [276, 277, 278, 279, 280, 281, 289, 291]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [292, 293, 294, 295, 296, 297, 298, 299]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [301, 309, 312, 313, 314, 315, 316, 318]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [329, 335, 336, 337, 338, 349, 355, 356]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [357, 358, 369, 377, 378, 379, 380, 389]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [397, 398, 406, 409, 417, 419, 420, 426]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [429, 437, 438, 439, 440, 446, 449, 457]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [459, 460, 461, 462, 463, 466, 477, 479]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [480, 486, 497, 499, 500, 501, 502, 503]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [506, 517, 519, 520, 521, 522, 523, 526]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [537, 539, 540, 541, 542, 543, 544, 545]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [546, 554, 557, 559, 560, 561, 562, 563]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [564, 565, 566, 574, 576, 577, 579, 580]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [582, 583, 584, 585, 586, 588, 597, 598]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [599, 600, 601, 603, 614, 620, 621, 622]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [623, 634, 640, 641, 642, 643, 654, 662]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [663, 664, 665, 671, 674, 682, 683, 691]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [694, 702, 704, 705, 711, 713, 714]
theorem t27 : g27.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27]
#print axioms ok
end SevenProof.SerialCore142
