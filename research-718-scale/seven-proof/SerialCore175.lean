import MaskPilot
namespace SevenProof.SerialCore175
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 570, 590, 592, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000400000000000000400005c0000000000000000000000000000004000000000000000000200000000000000200002e0000000000000000000000000000002000100000000000000100001700000000100001700017f0000000001000000000000001000097000000000000080000b80000000080100b8000bf800000000080000000000000080004b8005c00000000400005c0005fc00400805c4005fc001ff8000400005c00000000400025c002ffc000000200402e0002fe00000402e25c2fe000ffc000200002e00000000200012e0017fe017f00100201700017f0007fe01712e17f7007fe001ffc001700017f001000097100bff00bffe000100b8170bf8003ff0000970bfbff3ff000ffe000b8000bf80000004b8805ff805fff01ff805c0b85fc001ff8007ff85fdff9fffc07ff000ffc005fc001ff805c402ffdc2fff80ffff0005c2fe5fcffc003ffc002ffcfffffbff8007fe002fe000ffc0002017fee17ffc07fff81ffe17f2fe7fe001ffe003ffe7ffffdfffe03ff0017f4007fe001ffc17f70bffff3fffc0ffff0017f3ff7fefff001fff00bffefffffdff800bfa003ff000ffe000b85ffff9fffe07fff80fff9ffbff7ff000fff805fff7ffffeffff05fd001ff8007ff000ffc1fffcfffffbfffc07ffd001ffbfffff7ffc02fff80ffff7ffffcfe800ffc003ff8007fe002fe7ffffdfffe03ffe807ffdfffffbff0017ffc07fffbffffe7fff07fe001ffc003ff0017f41fffefffffdfff403ffe001ffdffbff3ffe03fffc0ffff3ffff43a000ffe001ff800bfa003ff7ffffefffa01fff001ffeffdff9fd001fffe07fff9ffffa1dfd07ff000ffc005fd001ff80ffff7ffffcfff800fff000ffcfe9fd0fff03fffc07ffd0effd0080007fe000fe800ffc003ffbffffe7fe8007ff8007fe7f4fe874001fffe03ffe877fe8047403ff0007f4007fe001ffc07fff3ff7f43ffc003ff0007f43a07403ff01fff403ff4023a40000003fa0003a000ffe001ff9ffbfa1d20001ff8003fa1d03a010000fffa01ffa011d20001001fd0001d0007ff000ffc01dfd0e91d00ffc001fd0001d00801001fd00ffd000e90000800000000e8000080007fe000fe8748e80400000fe8000e8040080000007fe80074800040000000074000040003ff0007f40047402004007f400074000040000000074003a400020000000000000020000000003fa0003a01002000000003a000020000000000001d200010000000000000010000000001fd0001d00001000000001d0000100000000000000100008000000000000000000000000000000e800008000000000000008000000000000000000400000000000000000000000000000074000040000000000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4452 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4452 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [6, 7, 8, 9, 10, 11, 12, 13]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [14, 15, 16, 17, 28, 29, 30, 31]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [32, 33, 34, 35, 36, 37, 38, 40]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [48, 49, 71, 88, 89, 90, 91, 92]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [93, 94, 108, 110, 111, 112, 113, 114]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [115, 116, 117, 131, 154, 165, 166, 167]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [168, 169, 170, 171, 172, 173, 174, 175]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [177, 191, 192, 193, 194, 195, 196, 197]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [214, 236, 237, 253, 254, 255, 256, 257]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [268, 269, 270, 271, 272, 273, 274, 275]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [276, 277, 278, 279, 291, 292, 293, 294]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [295, 296, 297, 298, 299, 300, 301, 302]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [313, 314, 315, 316, 317, 318, 319, 320]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [321, 322, 323, 325, 333, 335, 336, 337]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [338, 339, 356, 379, 393, 395, 396, 397]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [398, 399, 400, 401, 402, 416, 417, 418]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [419, 420, 421, 422, 423, 424, 425, 426]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [427, 439, 450, 461, 462, 476, 477, 478]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [479, 480, 481, 482, 499, 500, 501, 502]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [503, 504, 521, 522, 541, 543, 544, 545]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [546, 552, 553, 554, 555, 556, 557, 558]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [559, 560, 561, 562, 563, 564, 576, 577]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [578, 579, 580, 582, 583, 584, 585, 586]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [598, 599, 600, 601, 602, 603, 604, 605]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [606, 607, 608, 610, 618, 620, 621, 622]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [623, 624, 625, 626, 627, 628, 629, 630]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [641, 664, 678, 680, 681, 682, 683, 684]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [685, 686, 687, 701, 702, 703, 704, 705]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [706, 707, 708, 709, 710, 711]
theorem t28 : g28.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
#print axioms ok
end SevenProof.SerialCore175
