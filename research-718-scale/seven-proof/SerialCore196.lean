import MaskPilot
namespace SevenProof.SerialCore196
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 550, 570, 590, 592, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000040000400005c0000000000000000000000000000004000000000000000000000000000020000200002e0000000000000000000000000000002000000000000000000000001000010000170001700017f00000000000000000001000010000170000000000000000008000080000b8100b8000bf800000000000000000008000080000b800000000000000000400005c0005c0805fc005fc001ff80000000040000400005c0005c0005fc00000000000200002e0402e0402fe5c2fe000ffc0000000020000200002e0002e0002fe00000000000100001702017f2017f2e17fe007fe001ffc0010000170001700017f0017f0007fe00000080100b8100bf970bf970bff7f3ff000ffe00080000b8000b8000bf800bf8003ff000000400805c0805fcb85ffb85ffbf9fff007ff000ffc005c0005fc005fc005ff801ff8007ff000402e05c2fe5c2ffdfcffdfcfffffbff8007fe002e0002fe002fe002ffc00ffc003ff800201702e17f2e17fefe7fffe7ffffdfff003ff0017f4017f0017fe017fe007ffc01ffc003ff00170bf97f3ff7f3ffffeffffefffffdff800bfa00bf800bff003ff003ffe00ffe001ff800b85fcbf9ffbf9fffff7ffff7ffffeffd005fd005fd005ff801fff01fff007ffc00ffc005fd005fcffdffbffffbfffff7ffff7feffcfe802fe800ffc00fff803ff803ffe007fe002fe802fe7feffdffffdfffffbffffbff7fe7f4017f4007fe007ffc01fff01fff003ff4017f4017f4017fefffffdffffdfffff3fbff3fa7f43a003ff000ffe00fff801ff801ffa003fa00bfa003ff7ffffeffffefffff9fdff9fd3fa1d001ff8007ff007ffc00ffd00ffd001fd005fd001ff801fff7ffffcffffcfeffd0e9fd0e81d008003ff8007fe007fe800fe800fe8000e800ffc003ffbffffe7f7fe7f7fe874fe8740e804001ffc003ff003ff4007f4007f400074007fe001ffc01fff3fbff43bff43a7f40207402004000001ff8003fa003fa0003a0003a00002000ffe001ff9fdffa1d3fa1d3fa0103a01002000000ffc001fd001fd0001d0001d000010007ff000ffc00ffd0e9fd009fd0081d00001000000000000fe8000e8000e80000800008000000007fe000fe874fe8040e8040e800008000000000007f400074000740000400004000000003ff0007f4007f4020740007400004000000000000000003a000020000200000000000000000003fa0003a0103a0000200002000000000000000001d000010000100000000000000000001fd0001d0001d00001000010000000000000000000000008000000000000000000000000000000e800008000080000000000000000000000000000400000000000000000000000000000074000040000400000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4492 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4492 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [6, 7, 8, 9, 10, 11, 12, 13]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [14, 28, 29, 30, 31, 32, 33, 34]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [35, 36, 37, 48, 49, 50, 51, 52]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [53, 54, 55, 56, 57, 58, 60, 68]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [70, 71, 72, 73, 74, 75, 76, 77]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [78, 80, 88, 89, 100, 111, 131, 154]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [174, 185, 196, 197, 205, 207, 208, 209]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [210, 211, 212, 213, 214, 215, 217, 225]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [227, 228, 229, 230, 231, 232, 233, 234]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [235, 236, 237, 248, 249, 250, 251, 252]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [253, 254, 255, 256, 257, 271, 272, 273]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [274, 275, 276, 277, 278, 279, 293, 294]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [295, 296, 297, 298, 299, 313, 314, 315]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [316, 317, 318, 319, 320, 321, 322, 333]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [335, 336, 337, 338, 339, 340, 341, 342]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [343, 345, 353, 355, 356, 357, 358, 359]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [360, 361, 362, 363, 365, 373, 375, 376]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [377, 378, 379, 380, 381, 382, 383, 385]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [396, 419, 439, 461, 462, 470, 481, 482]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [490, 492, 493, 501, 503, 504, 505, 506]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [512, 513, 514, 515, 516, 517, 518, 519]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [520, 521, 522, 533, 534, 535, 536, 537]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [538, 539, 540, 541, 542, 543, 544, 556]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [557, 558, 559, 560, 561, 562, 563, 564]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [578, 579, 580, 582, 583, 584, 585, 586]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [598, 599, 600, 601, 602, 603, 604, 605]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [606, 607, 618, 620, 621, 622, 623, 624]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [625, 626, 627, 628, 629, 630, 638, 640]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [641, 642, 643, 644, 645, 646, 647, 648]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [650, 658, 660, 661, 662, 663, 664, 665]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [666, 667, 668, 669, 670, 681, 704]
theorem t30 : g30.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30]
#print axioms ok
end SevenProof.SerialCore196
