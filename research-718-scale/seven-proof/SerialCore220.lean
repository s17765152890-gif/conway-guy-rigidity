import MaskPilot
namespace SevenProof.SerialCore220
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 550, 570, 587, 590, 592]
def d : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000040000000004000040002500000000000000000000000000000004000000000000000000000000000000000000400000000000000000020000000002000020001280000000100001000094000100009402094004b5000000000010000000001000010000940000000000000001000000000100001000094000000008000080004a000080004a0104a0025a800400025008250012d408250092d44b2d4016b4400004000250000400025008250412d400000400004000250000400025000250012d4002000128041280096a041280496a2596a04b5a2094024b512cb5025bd12cb512dbd96fad105699402094004b502094124b512cb5945ad100009400094004b500094004b5104b5025ad104a0125a8965a812de8965a896decb7d6896f4cb2d44b6f65bef44b7f65beb65bfb6d7da6505b2d44b2d4496f44b2d65b6f65beb6d55a650012d4012d4016f4412d4496f6596b44b7a6596a25b7b2df7a25bfb2df5b2dfdb6ffd32dfd96fad96ffdb7fed96fedb7f6df5f6dbd36cb516dbd96fbd96dfd96fadb7fedb5f6dbd14cb5005bd105bd125fd965bd96dedb7de996fecb7d6cb7fedbff6cb7f6dbfb6dbff6dffb65bfb6dfdb7dffb6ffdb7d7db7f6dbff4db7f65beb65bff6dffb6dffb6dfdb6f7db6f4d37f4116f4417f6597f65b7b6df7b6dffb6ffdb2dfdb6fed36ffdb7fedb6fedb7f6df7fedbff6df5f6dffb6ffdf6dfdb6fedb6ffdb7fed96fedb7f69b7fedbff6dbdf6dbdb4dfd34dfd045ed105fd965edb7dedb7f6dbff6dbff6dffb4dafb4dfdb65ffb6dfdb7d7db7fedbff7db7f6dbfb4dbff6dffb6dbfb6dfda6dffb6ffda6d7da6fed32f7db6f6d37b4d37f4917b4117b4015a6517b6df5b6ffdb6bed37f6d37bed37b6d15a6d97b6df5f6dfdb6fed36ffdb7fed36bed37f6997fedb7f69b5f69bfb48bdf69bdb48ad34cbda45ad34ded24569045ed00569005690014cb556dafb4dedb4d69a45ed24569a4569b414cb7d6dbfb4dafb4dfda45efb4deda4569a65ed22d7da6f6d22b4d22f6902b4d22b4900a4116b4815a4115a400520015a4005200052000116b4535a6915a490520815a40052080532d4116bed37b6915a6917b4815a6915a4805208b5a40ad348ad24029040ad200290402900008005690014800148000400014800040000400000569041482014800040001480004000045ad00569a4569201482056900148201480004002b4800a4100a400020000a4000200002000000005200010000100000000010000000000000000520001000010000000001000000000015a400520805200010000520001000010000000029000080000800000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000014800040000400000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4550 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4550 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [1, 7, 10, 13, 24, 27, 30, 41]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [47, 50, 53, 61, 64, 67, 70, 78]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [81, 84, 87, 90, 101, 104, 107, 118]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [121, 124, 125, 127, 130, 138, 141, 144]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [147, 155, 158, 160, 161, 164, 167, 178]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [181, 184, 195, 198, 201, 204, 209, 215]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [218, 221, 224, 229, 232, 235, 237, 238]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [241, 249, 251, 252, 255, 257, 258, 261]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [269, 271, 272, 273, 274, 275, 277, 278]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [279, 281, 286, 289, 291, 292, 293, 295]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [296, 297, 298, 299, 301, 309, 312, 313]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [315, 318, 319, 321, 326, 329, 332, 335]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [341, 346, 349, 352, 355, 363, 366, 369]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [372, 383, 386, 389, 392, 403, 406, 409]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [420, 423, 425, 426, 429, 432, 434, 440]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [443, 445, 446, 449, 457, 460, 463, 466]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [467, 469, 480, 483, 486, 489, 497, 500]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [503, 509, 511, 517, 520, 523, 534, 537]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [540, 551, 557, 560, 563, 571, 574, 577]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [580, 588, 591, 597, 600, 611, 614, 617]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [628, 631, 634, 637, 640, 648, 651, 654]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [657, 665, 668, 670, 671, 674, 677, 688]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [691, 694, 705, 708, 710, 711, 714, 717]
theorem t22 : g22.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22]
#print axioms ok
end SevenProof.SerialCore220
