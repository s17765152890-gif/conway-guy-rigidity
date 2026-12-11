import MaskPilot
namespace SevenProof.SerialCore188
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 550, 570, 581, 590, 592, 593]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000001000010020160000000000000000000000000000001000000000000000000000000000008000080100b0000000000000000000000000000000800000000000000000000000400004008058080580b05f000000000000000000004000040080580000000000000000020000200402c0402c0582f8000000000000000000020000200402c0000000000000000010020160201602c17c2c17c2f87f0000000001000010020160201602c17c00000000000080100b0100b0160be160be17c3f80000000008000080100b0100b0160be00000000000040080580b05f0b05f0be5fcbe1fc3f87d00004008058080580b05f0b05f0be1fc000000200402c0582f8582f85f2fe5f0fe1fc3e8000200402c0402c0582f8582f85f0fe000000100201602c17c2f97f2f97f2fe7f4fe1fc3e8340201602c17c2c17c2f97f2f87f0fe1f4000100b0160be17cbf97c3f97f3fa7f0fe1f41a0100b0160be160be17cbf97c3f87f0fa000080580b05f0be5fcbf9fdbf9ff3fa7f0fa1f41a0580b05f0be5fcbe5fcbf9fd3f87f0fa0d0080582f85f0fe5fcfedfcbf9fd3f87d0fa0d02c0582f85f2fe5f0fe5fcfe9fc3f87d0680402c17c2f87f2fe7fefedfcfe9fd3e87d0681f02c17c2f97f2fe7f6fe7fcfe9fc3e87d0681602c17c3f97f2ff7f6fe7f4fe9fc3e834068160be17c3f97f3fa7f2fe7f4fe1f43e8340b0160be1fcbf97f3fb7f7fa7f4fe1f41a0340b05f0be1fcbf9ff3fb7f3fa7f4fa1f41a07c0b05f0be5fcbf9fdbfbff3fa7f0fa1f41a0100b05f0fe1fcbf9fd3f87d3fa7d0fa0d01a0582f85f0fe5fcfe9fdbf9fd3f87d0fa0d0080582f87f0fe5fcfe9fd3e9fd3e87d0680d02c17c2f87f2fe7fcfedfcfe9fd3e87d0680d0080002f87f0fe1f4fe9f43e8343e8340680402c17c3f87f2fe7f4fe1f4fe9f43e8340680400017c3f87f0fa7f4fa1f41a1f41a034020160be1fc3f97f3fa7f4fa7f4fa1f41a034020040000003f87d0fa0d0fa0d01a0101a010020000be1fc3f87d3fa7d0fa0d0fa0d01a010020000001fc3e87d0687d0680d0080d0080100005f0fe1fc3e9fd3e87d0687d0680d008010000000000003e834068040680400800008000000000fe1f43e8343e8340680406804008000000000001f41a0340203402004000040000000007f0fa1f41a1f41a0340203402004000000000000000001a010020000200000000000000000000fa0d01a0101a0100200002000000000000000000d0080100001000000000000000000007d0680d0080d008010000100000000000000000000000080000000000000000000000000000006804008000080000000000000000000000000000400000000000000000000000000000034020040000400000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4479 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4479 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [4, 5, 7, 15, 16, 24, 26, 27]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [35, 36, 37, 38, 44, 46, 47, 48]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [49, 55, 57, 58, 59, 60, 61, 64]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [66, 67, 68, 69, 70, 71, 73, 76]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [77, 78, 79, 80, 81, 82, 84, 87]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [88, 89, 90, 91, 93, 99, 100, 101]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [102, 110, 111, 113, 121, 122, 124, 132]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [133, 141, 144, 152, 161, 163, 164, 172]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [174, 175, 183, 184, 185, 186, 192, 194]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [195, 196, 197, 198, 201, 203, 204, 205]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [206, 207, 208, 209, 212, 214, 215, 216]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [217, 218, 219, 221, 224, 225, 226, 227]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [228, 230, 236, 237, 238, 239, 241, 247]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [248, 249, 250, 258, 259, 261, 269, 270]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [280, 281, 289, 292, 300, 301, 309, 311]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [312, 320, 322, 323, 329, 331, 332, 333]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [334, 340, 342, 343, 344, 345, 346, 349]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [351, 352, 353, 354, 355, 356, 362, 363]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [364, 365, 366, 367, 369, 372, 373, 374]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [375, 376, 378, 384, 385, 386, 387, 389]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [395, 396, 398, 406, 407, 409, 417, 418]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [426, 429, 437, 448, 449, 457, 459, 460]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [468, 469, 470, 471, 477, 479, 480, 481]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [482, 488, 490, 491, 492, 493, 494, 497]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [499, 500, 501, 502, 503, 504, 505, 506]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [508, 509, 511, 512, 513, 514, 515, 517]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [520, 521, 522, 523, 524, 526, 532, 533]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [534, 535, 543, 544, 545, 546, 554, 555]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [557, 565, 566, 574, 576, 577, 585, 586]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [588, 596, 597, 605, 607, 608, 614, 616]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [617, 618, 619, 625, 627, 628, 629, 630]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [631, 634, 636, 637, 638, 639, 640, 641]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [642, 645, 647, 648, 649, 650, 651, 652]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [654, 657, 658, 659, 660, 661, 663, 669]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [670, 671, 672, 674, 680, 681, 682, 683]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [691, 692, 694, 702, 703, 711, 713, 714]
theorem t35 : g35.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35]
#print axioms ok
end SevenProof.SerialCore188
