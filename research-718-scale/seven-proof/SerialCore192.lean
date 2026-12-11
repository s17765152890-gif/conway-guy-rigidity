import MaskPilot
namespace SevenProof.SerialCore192
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 550, 570, 587, 590, 592, 593]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000001000010000960000000000000000000000000000001000000000000000000000000000008000080004b000000000000000000000000000000080000000000000000000000040000400025800258012df000000000000000000004000040002580000000000000000020000200012c0412c0096f8000000000000000000020000200012c00000000000000000100009600096024b7c04b7c05bff00000000010000100009600096004b7c00000000000080004b0104b0125be965be02dff80000000008000080004b0004b0025be0000000000004000258092df092df4b6ffc16ffc17ffd0000400025800258012df012df016ffc000000200412c0496fa596fa5b7fedf7fe0bffe8000200012c0012c0096f8096f80b7fe0000001002096024b7d2dbff2dbff6ffff45fff41ffb400096004b7c04b7c05bff05bff05fff4000104b0965be96dffb7dffb7fffbffffa0ffda0004b0025be025be02dff82dff82fffa000082584b2df4b6ffdbfffdbfffdffffd07fed01f6d8012df016ffc16ffc17ffd17ffd07fed0002596fadf7fedfffeffffefffffffff680fb6c0096f80b7fe0b7fe0bffe8bffe83ff680012cb7d6fbff6ffff7ffff7ffffffffb407db600db7c05bff05fff45fff45fff41ffb407db6004b7dffbffffbffffffffdffffdffbed2006dbe02dff82fffa2fffa2fffa0ffda03edb0025beffdffffdffffffffeffffeffdf690036df016ffc17ffd17ffd17ffd07fed01f6d8036df016fffffffff7ffff7fffb7fefb5f69a4000b7fe0bffe8bffe83ff683ff680fb4801b6f80b7ffffffffbffffbfffdbff7dafb4d20005bff05fff45fff41ffb41ffb407da400db7c05bff05ffffdfffedfffedffb697da690d2080002fffa0ffda0ffda03ed203ed200690002dff82ffffeffff6ffdf6ffdb4bed348690400017ffd07fed07fed01f6901f69003480016ffc17ffd17fffb7feda7feda5f692034820040000003ff680fb480fb4801a4001a400020000bffe83ff7dbff6d2fb4d2fb4901a410020000001ffb407da407da400d2000d2000100005fff41ffb41ffb697da487da480d200010000000000003ed20069000690000800008000000000ffda03ed34bed240690406900008000000000001f6900348003480004000040000000007fed01f6901f6920348003480004000000000000000001a400020000200000000000000000000fb4801a4101a4000200002000000000000000000d2000100001000000000000000000007da400d2000d200010000100000000000000000000000080000000000000000000000000000006900008000080000000000000000000000000000400000000000000000000000000000034800040000400000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4485 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4485 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [7, 9, 10, 11, 13, 27, 29, 30]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [31, 32, 33, 44, 47, 49, 50, 51]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [52, 53, 54, 55, 61, 64, 67, 70]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [71, 72, 73, 74, 75, 76, 77, 78]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [79, 81, 82, 84, 87, 93, 104, 124]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [161, 181, 192, 198, 201, 203, 204, 206]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [207, 208, 209, 210, 211, 212, 213, 214]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [215, 218, 221, 224, 230, 231, 232, 233]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [234, 235, 236, 238, 241, 252, 253, 254]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [255, 256, 258, 272, 274, 275, 276, 278]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [292, 294, 295, 296, 298, 312, 314, 315]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [316, 317, 318, 329, 332, 334, 335, 336]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [337, 338, 339, 340, 346, 349, 352, 355]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [356, 357, 358, 359, 360, 361, 362, 363]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [366, 369, 372, 378, 379, 380, 381, 382]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [383, 384, 386, 389, 426, 446, 463, 466]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [477, 483, 486, 488, 494, 497, 499, 500]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [503, 505, 506, 508, 509, 511, 512, 513]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [514, 515, 516, 517, 518, 519, 520, 521]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [523, 526, 537, 538, 539, 540, 541, 543]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [557, 559, 560, 561, 563, 577, 579, 580]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [582, 583, 597, 599, 600, 601, 602, 603]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [614, 617, 619, 620, 621, 622, 623, 624]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [625, 631, 634, 636, 637, 639, 640, 641]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [642, 643, 644, 645, 646, 647, 648, 651]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [654, 657, 663, 664, 665, 666, 667, 668]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [669, 671, 674, 711]
theorem t26 : g26.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26]
#print axioms ok
end SevenProof.SerialCore192
