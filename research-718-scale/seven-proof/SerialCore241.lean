import MaskPilot
namespace SevenProof.SerialCore241
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 550, 587, 590, 592, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000400000000040000000025400000000000000000000000000000040000000000000000000000000000000000004000000000000000000200000000020000000012a0000000100000000095000000009502000004bd500000000010000000001000000000950000000000000001000000000100001000095000000008000000004a800000004a810000025ea80000025408000012f548000012f54a800017bf500000000254000000025408000412f540000400004000254000400025400254012f540000012a040000097aa40000097aa540004bdfa800004bd52a00005ffd6a04005efd7aa00057ff502000004bd52000104bd52a00955efd40009500095004bd50095004bd504bd525efd4000025ea9500002ffeb500012f7ebd50017fffa810017bf5ea90017ffdea95015fff7ea00057ef54a800417ff5a802557bf5ea92f55ffd4012f5412f5417ff512f5497bf557bf5bfffd40000bdfaf54004bffef54005efffbf5005fff7aa54057ffffad4057ffdfaf5415ffffea00055efd7aa0955fff7aa4bd57ffdfadffd5fbd505efd45ffd65fff55efd6f7ffd57ff7fffbd50002bffffd4017bffefd5015ffffff5015fff7ebd5057efffbd5057ffffefd4157ffdea80015ffffeb2f55fff7eb7bf57ffffbfffd57bf515ffd57ffdfdfff55ffdefffff57efefffbf50002bf7ffd4057ffffff5415fbffef5415fffffff5055efffbf5055ffffffd4057ffdfa80015fbffefefd5ffffef7ff55fff7f7ffd57ff515fbd57fffbffffd5fbdafdfff55e9afffff50002af7ffd5057efffffd4157bffefd4157afdfff5015ffffff50157efffbd0057ffffa800157bfffdffd57ffded7ef55fff4d7ff457ef4157bf57ff6bf7ffd57a4abdfff5520abd7ef54000afffff5055ebf7ffd4056bffffd4054abdfff4015fbffef40055efffa40055ebf7a000057fffb5fbd55fbd255e915ffd055e9055e90057ff55e92af5fbd54802b5ffd04002a55efd4000afdfff50152af7ffd0012af5fbd00102bfffd00157afde900015affe8000152af48000057ef4957a4157a401520157a401520015200057ef55200a957a410000957a400000815ffd4000abd7ef40040ad7ff40000a957a400002bf7a400054abd2000004abd20000040a900000055e900548005480004000548000400004000055e904000205480000000548000000015fbd00002a55e900000255e90000020548000002af480000102a400000002a4000000002000000015200010000100000000010000000000000001520000000010000000001000000000157a4000008152000000015200000000100000000a9000000000800000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000054800000000400000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4574 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4574 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [15, 17, 19, 20, 21, 22, 23, 25]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [27, 29, 34, 48, 55, 57, 59, 60]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [61, 62, 63, 65, 67, 69, 97, 99]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [101, 102, 103, 104, 105, 106, 107, 109]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [111, 125, 132, 134, 136, 137, 138, 139]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [140, 141, 142, 143, 144, 145, 146, 147]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [148, 149, 151, 153, 160, 174, 182, 189]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [191, 193, 214, 219, 231, 233, 235, 237]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [251, 259, 273, 275, 277, 279, 291, 293]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [295, 296, 297, 299, 301, 308, 313, 315]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [317, 319, 336, 357, 359, 361, 368, 373]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [376, 378, 385, 399, 401, 403, 405, 410]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [412, 413, 416, 418, 439, 441, 443, 444]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [445, 446, 447, 448, 449, 450, 451, 452]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [453, 454, 455, 456, 458, 460, 462, 467]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [481, 483, 485, 487, 488, 489, 490, 491]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [493, 495, 502, 525, 527, 529, 530, 531]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [532, 533, 535, 537, 539, 544, 558, 565]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [567, 569, 571, 572, 573, 575, 577, 579]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [584, 586, 607, 609, 611, 612, 613, 614]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [615, 616, 617, 619, 621, 647, 649, 651]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [652, 653, 654, 655, 656, 657, 659, 661]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [663, 670, 684, 689, 691, 692, 693, 694]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [695, 696, 697, 698, 699, 701, 703]
theorem t23 : g23.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23]
#print axioms ok
end SevenProof.SerialCore241
