import MaskPilot
namespace SevenProof.SerialCore136
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 570, 587, 590, 592]
def d : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000040000000004000040002500000000000000000000000000000004000000000000000000200000000020000200012800000000000000000000000000000020001000000000100001000094000100009400094004b500000000001000000000100001000094000000008000080004a000080004a0104a0025a8000000000080000000008000480004a00250000400025000250012d400250092d4412d4016b4400004000250000400025000250012d4002000128041280096a041280496a2596a00b5a2000020001280012000128009680096a04b500094024b5004b5025bd124b512dbd945ad105699400094004b500094004b5104b5025ad104a0125a8965a812de8965a896decb7d6882b4ca0004a0025a8025a0025a892de812d6896f4092d44b6f4496f44b7f65b6f65bfb6d55a650532d4012d4016f4412d4496f6596b44b7a6596a25b7b2df7a25bfb2df5b2dfdb6bed3282996a0096a00b7a24b7a24b7b2dbda25bd32dfd12dbd96ffd96dfd96fedb7fedb5f6dbd14cb5045bd105bd125fd965bd96dedb7de996fecb7d6cb7fedbff6cb7f6dbfb6dafb6de9a65a822de882de892fecb6f6cb6f6dbff4cb7f65bfb65bff6dffb6dffb6dfdb6f7db6f4d37f4116f4417f6597f65b7b6df7b6dffb6ffdb2dfdb6fed36ffdb7fedb6fedb7b69b7a69bfa08b5a20bfb2cbdb2dbdb6fedb6ffdb7fed96fedb7f69b7fedbff6dbdf6dbdb4dfd34dfd045ed105fd965edb7dedb7f6dbff6dbff6dffb4dbfb4dfda65ffb6deda6deda6fe922f6822f6882b4cb2f6dbeb6dbfb6dfda6dffb6ffda6d7da6fed32f7db6f6d37b4d37f4917b4117b4415a6517b6df5b6ffdb6fed37f6d37fed37b6917f6997b48b7b69bda48bda48bda00ad200ad3282996fadb7f69b5f69bfb48bdf69bdb48ad34cbda45ad34ded24569045ed00569005699414cb556dbfb4dedb4dfda45ed245eda4569205ed22d6902f6922b4800b4802b4800a4000a65a822d7da6f6d22b4d22f6902b4d22b4900a4116b4815a4115a400520015a40052000532d4116b4537b6915a4917b4815a4015a480520015a40ad2002d2002900009000290000800008b5a00ad348ad24029040ad20029040290000800569001480014800040001480004000045ad005690456920148005690014800148000400014800a4000240002000000000200000000002b4800a4100a400020000a400020000200000000520001000010000000001000000000015a400520005200010000520001000010000000001000080000000000000000000000000000002900008000080000000008000000000000000000400000000000000000000000000000014800040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4402 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4402 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [1, 4, 6, 7, 8, 10, 11, 12]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [13, 14, 16, 24, 27, 28, 30, 33]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [34, 36, 41, 44, 47, 48, 50, 53]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [56, 61, 64, 67, 70, 78, 81, 84]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [87, 90, 101, 104, 107, 118, 121, 124]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [125, 127, 130, 138, 141, 144, 147, 155]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [158, 160, 161, 164, 167, 178, 181, 184]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [195, 198, 201, 204, 209, 215, 218, 221]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [224, 229, 232, 235, 237, 238, 241, 249]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [251, 252, 255, 257, 258, 261, 269, 271]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [272, 273, 274, 275, 277, 278, 279, 281]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [286, 289, 291, 292, 293, 295, 296, 297]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [298, 299, 301, 309, 312, 313, 315, 318]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [319, 321, 326, 329, 332, 335, 341, 346]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [349, 352, 355, 363, 366, 369, 372, 383]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [386, 389, 392, 403, 406, 409, 420, 423]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [425, 426, 429, 432, 440, 443, 445, 446]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [449, 457, 460, 462, 463, 466, 467, 469]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [480, 483, 486, 489, 494, 497, 500, 502]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [503, 506, 509, 514, 517, 520, 522, 523]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [526, 534, 536, 537, 539, 540, 542, 543]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [544, 546, 551, 554, 556, 557, 558, 559]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [560, 562, 563, 564, 566, 571, 574, 576]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [577, 578, 580, 582, 583, 584, 586, 588]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [591, 597, 598, 600, 603, 604, 606, 611]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [614, 617, 620, 626, 628, 631, 634, 637]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [640, 648, 651, 654, 657, 665, 668, 670]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [671, 674, 677, 688, 691, 694, 705, 708]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [710, 711, 714, 717]
theorem t28 : g28.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
#print axioms ok
end SevenProof.SerialCore136
