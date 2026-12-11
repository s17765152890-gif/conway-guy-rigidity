import MaskPilot
namespace SevenProof.SerialCore157
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 587, 590, 592, 594]
def d : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000040000000004000040002540000000000000000000000000000004000000000000000000200000000020000000012a00000000000000000000000000000020001000000000100001000095000100009500095004bd50000000001000000000100001000095000000008000000004a800000004a810000025ea800000000080000000008000400004a80254000400025400254012f540254092f5412f5417bf500004000254000400025400254012f540000012a040000097aa40000497aa540000bdfa8000000012a001000012a009500097aa4bd50095024bd504bd525ffd44bd52fefd55efd457ff500095004bd50095004bd504bd525efd4000125ea9500012ffeb500097f7ebd50002bffa800000025ea82540025ea92f5412f7eb7ff512f54bfbf517ff5bfffd57bf5fffff55ffd457ef5412f5417ff512f5497bf557bf5bfffd40025fdfaf54025fffef5412fffffbf50002bf7aa000000bffacbd504bdfafefd45fffeffff55efd7ffff55fff7ffffd57ffdfffffd5fbd555efd45ffd65fff55efd7f7ffd57ff7fffbd504bffffffd44bffffefd45efffffff50002af7ea000012fffbfbf517bffffffd57ffdfffff55ffffffef55fff7fffff57ffffffffd57bf515ffd57ffdfdfff55fffffffff57efffffbf517ffff7ffd57bffffffd55ffffffef40000affea00005efffffff557ffffffbd57ffdffffd15fbffffefd5fffffffff55fff7f7ffd57ff515fbd57ffffffffd5fffffdfff55efffffff55fffff7ffd57ffffffbd15fbfbffe900000afdea80015ffffffef457efffffa457ffffffa4157bfffdffd57ffdfd7ef55fff4d7ff457ef5557bf57fffff7ffd57ffffdfff55ffffd7ef55fffeffff457efebf7a4157a6bffa000000abdfa80015fbffffe9055effff48055ebf7f480057fffb5fbd55fbd255e915ffd055e9055efd457ff55fffff5fbd57fffb5ffd15fbfa55e915ffdafde9055e92af48005482af480000002bffa800157afdfd20015affe9000152af49000057ef4957a4157a401520157a401520015ffd457ef557efe957a457ff4957a4157a481520157a4abd20015200a900001000a9000000002bf7a000054abd2400004abd20000040a900000055e900548005480004000548000400015fbd055e9055e920548055e90054800548000400054802a400004000200000000020000000002af480000102a400000002a400000000200000001520001000010000000001000000000157a40152001520001000152000100001000000000100008000000000000000000000000000000a900000000080000000008000000000000000000400000000000000000000000000000054800040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4426 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4426 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [6, 8, 10, 11, 12, 13, 14, 15]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [16, 17, 18, 19, 20, 21, 22, 23]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [24, 25, 26, 27, 29, 34, 63, 65]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [67, 69, 71, 100, 105, 107, 109, 111]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [125, 145, 147, 148, 149, 151, 153, 160]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [182, 189, 191, 193, 231, 233, 235, 237]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [251, 259, 273, 275, 277, 279, 291, 293]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [295, 296, 297, 299, 301, 308, 313, 315]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [317, 319, 357, 359, 361, 385, 399, 401]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [403, 405, 410, 439, 441, 443, 445, 467]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [481, 483, 485, 487, 516, 521, 523, 524]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [525, 527, 529, 536, 544, 558, 560, 561]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [563, 564, 565, 566, 567, 568, 569, 571]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [572, 573, 574, 575, 576, 577, 578, 579]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [580, 582, 584, 586, 598, 600, 602, 604]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [605, 606, 607, 608, 609, 610, 611, 612]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [613, 614, 615, 616, 617, 619, 621, 650]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [655, 657, 658, 659, 661, 663, 670, 692]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [694, 695, 697, 698, 699, 701, 703]
theorem t18 : g18.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18]
#print axioms ok
end SevenProof.SerialCore157
