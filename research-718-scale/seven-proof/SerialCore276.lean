import MaskPilot
namespace SevenProof.SerialCore276
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 550, 570, 587, 590, 592, 593]
def d : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000010000100009600000000000000000000000000000010000000000000000000000000000000000001000000000000000000000000000008000080004b00000000000000000040000400025808258012df0000000000000000000040000400025800000000000000000000000004000040002580000000000000000020000200012c0412c0096f800000000000100009602096024b7d2cb7c05bff00000000010000100009602096004b7c0000000000000010000100009600096004b7c00000000000080004b0104b0125be965be02dff80000004008258092df4b2df4b6ffdbeffc17ffd0000400025808258092df4b2df016ffc000000000400025800258012df012df016ffc000000200412c0496fa596fa5b7fedf7fe0bffe8000209612cb7d2dbff6fbff6ffff7ffff41ffb402096024b7d2cb7d2dbff6fbff05fff40001000096004b7c04b7c05bff05bff05fff4000104b0965be96dffb7dffb7fffbffffa0ffda0104b2df5beffdbfffdffffdffffffffed01f6d84b2df4b6ffdbeffdbfffdffffd07fed000258012df016ffc16ffc17ffd17ffd07fed0002596fadf7fedfffeffffefffffffff680fb6c2596fbff7ffff7fffffffffffffbff7da412db7d6fbff6ffff7ffff7ffffffffb407db6004b7c05bff05fff45fff45fff41ffb407db6004b7dffbffffbffffffffdffffdffbed2096dbeb7dfffffffffffffffffffffdf6bedb4825beffdffffdffffffffeffffeffdf690036df016ffc17ffd17ffd17ffd07fed01f690036df016fffffffff7ffff7fffb7fefb5f6da412df7feffffffffffffff7ffff7fefb4d21b6f80b7ffffffffbffffbfffdbff7dafb4d20005bff05fff45fff41ffb41ffb407da400d20005bff05ffffdfffedffbedffb697da690db7c05bffffffffdffffdfffedffbed7da690402dff82ffffeffff6ffdf6ffdb4bed348690400017ffd07fed07fed01f6901f6900348000400017ffd07fefb7feda5f69a5f69203482016ffc17ffff7fffb7fefb7feda5f69a434820000bffe83ff7dbff6d2fb4d2fb4901a410020000001ffb407da407da400d2000d200010000000001ffb407da697da480d2080d2000100005fff41ffbedffb697da697da480d208010000000ffda03ed34bed240690406900008000000000001f690034800348000400004000000000000001f6900348203480004000040000000007fed01f69a5f6920348203480004000000000000fb4801a4101a4000200002000000000000000000d200010000100000000000000000000000000d2000100001000000000000000000007da400d2080d200010000100000000000000000069000080000800000000000000000000000000004000000000000000000000000000000000000400000000000000000000000000000034800040000400000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4633 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4633 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [44, 50, 53, 55, 61, 64, 67, 70]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [72, 73, 75, 76, 77, 78, 79, 81]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [82, 84, 87, 93, 104, 124, 161, 181]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [192, 198, 201, 203, 204, 206, 207, 208]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [209, 210, 211, 212, 213, 214, 215, 218]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [221, 224, 230, 231, 232, 233, 234, 235]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [236, 238, 241, 252, 253, 254, 255, 256]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [258, 272, 274, 275, 276, 278, 292, 294]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [295, 296, 298, 312, 314, 315, 316, 317]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [318, 329, 332, 334, 335, 336, 337, 338]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [339, 340, 346, 349, 351, 352, 354, 355]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [356, 357, 358, 359, 360, 361, 362, 363]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [366, 369, 372, 378, 379, 380, 381, 382]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [383, 384, 386, 389, 426, 446, 463, 466]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [477, 483, 486, 488, 494, 497, 500, 503]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [505, 506, 508, 509, 511, 512, 514, 515]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [517, 520, 526, 537, 614, 625, 631, 634]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [636, 637, 640, 642, 643, 645, 646, 647]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [648, 651, 654, 657, 663, 664, 665, 666]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [667, 668, 669, 671, 674, 711]
theorem t19 : g19.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19]
#print axioms ok
end SevenProof.SerialCore276
