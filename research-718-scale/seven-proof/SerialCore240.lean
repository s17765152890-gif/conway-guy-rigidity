import MaskPilot
namespace SevenProof.SerialCore240
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 550, 587, 590, 592, 593]
def d : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000100000000010000000009600000000000000000000000000000010000000000000000000000000000000000001000000000000000000080000000008000000004b00000000400000000258000000025808000012df000000000040000000004000000002580000000000000004000000000400004000258000000020000000012c000000012c040000096f80000009602000004b7c2000004b7d2c00005bff00000000096000000009602000104b7c0000100001000096000100009600096004b7c0000004b010000025be10000025be9600012dff8000012df4b000016ffcb010016ffdbe00017ffd808000012df08000412df4b002596ffc00025800258012df00258012df412df096ffc0000096fa580000b7fe580004b7fedf0005bffec04005bff6f84005fff6fa5805fff7fe0001ffb7d2c00105bff2c00965bff6f84b7dfff6004b7c04b7c05bff04b7c25bff65bff2dfff600002dffb7c0012fffb7d0016fffbff0017ffdbe96017ffdff96017ffdffb7c07fefffb0001f6ffdbe02597ffdbe12df7ffdff96ffffedf016ffc16ffc97ffd96ffcb7ffdf7ffdbffedf0000bffeffc005bffeffd805fff7ffd805fff7fedf01ffbffedf01ffbffeffc07dfff6f8000dfff7fe4b7dfff7fe5bffffbffedfff7dbff05fff65fff6dfff7dfff6fffbffffb6fffbff0000ffdfff6017ffdfff7c07fefffb7c07fefffbff01f6fffbff01f7ffdfff4037ffdff80007fefffb6ffffefffb7ffdf7ffdb7ffd37ffd07fedf7ffdbffeffffed3ff7ffdf693ff7ffd8000fb7ffdf01ffbffeffc07dbffeffc07dbff7ffd00dfff7ffd00dffbffed001ffbffe80007dbffedfff7dfff69ffb4dfff49ffb41ffb407dbffffb4ffdfff7da43edfff4d203edffb7c0006fffbff01f6ffdfff4034ffdfff4034bedfff4007fefffb4005f6fffa4001f6ffda000037ffda7fed37fed21f6907fed01f6901f690037ffdf690fb7fed34801a7fed04001a5f6ffc0003ff7ffd00d2fb7ffd0010fb7fed00101bffed0007dbff690000d3ff680000d2fb4800001ffb487da417da400d2007da400d2000d20001ffb4d200697da41000087da40000080dfff40003edffb4004069ffb40000697da400000ffda400034bed20000043ed20000040690000001f690034800348000400034800040000400001f6904000203480000000348000000007fed00001a5f690000021f690000020348000000fb480000101a400000001a400000000200000000d200010000100000000010000000000000000d2000000001000000000100000000007da40000080d200000000d20000000010000000069000000000800000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000034800000000400000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4573 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4573 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [7, 18, 19, 20, 21, 22, 23, 24]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [30, 33, 47, 58, 59, 60, 61, 62]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [63, 64, 70, 84, 98, 100, 101, 102]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [103, 104, 105, 106, 107, 110, 124, 135]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [136, 137, 138, 139, 140, 141, 142, 143]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [144, 145, 146, 147, 148, 149, 150, 161]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [175, 178, 181, 201, 215, 218, 232, 238]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [252, 255, 258, 272, 274, 275, 278, 292]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [294, 295, 296, 297, 298, 309, 312, 318]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [332, 335, 349, 369, 372, 374, 375, 386]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [400, 406, 409, 411, 412, 414, 415, 426]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [440, 443, 444, 445, 446, 447, 448, 449]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [450, 451, 452, 453, 454, 455, 456, 457]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [463, 466, 480, 486, 487, 488, 489, 490]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [491, 492, 503, 517, 528, 529, 530, 531]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [532, 533, 534, 540, 543, 557, 568, 569]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [571, 572, 573, 574, 580, 583, 608, 610]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [611, 612, 613, 614, 615, 616, 617, 620]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [634, 648, 650, 651, 652, 653, 654, 655]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [656, 657, 660, 671, 685, 688, 690, 691]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [692, 693, 694, 695, 696, 697, 698, 699]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [700, 711]
theorem t21 : g21.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21]
#print axioms ok
end SevenProof.SerialCore240
