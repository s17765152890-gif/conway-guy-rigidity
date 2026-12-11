import MaskPilot
namespace SevenProof.SerialCore156
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 587, 590, 592, 593]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000010000000001000010000960000000000000000000000000000001000000000000000000080000000008000000004b000000000000000000000000000000080004000000000400004000258000400025800258012df00000000004000000000400004000258000000020000000012c000000012c040000096f8000000000200000000020001000012c0096000100009600096004b7c0096024b7d04b7c05bff00001000096000100009600096004b7c0000004b010000025be10000125be9600002dff8000000004b000400004b002580025be12df00258092df012df096ffc12df4b6ffd96ffc17ffd800258012df00258012df412df096ffc0000496fa580004b7fe580025b7fedf0000bffec000000096f809600096fa4b7c04b7fe5bff04b7d2dbff05bff2dfff65bff6ffff7dfff61ffb7c04b7c05bff04b7d25bff65bff2dfff600096dffb7c0096fffb7c04b7fffbff0000ffdbe0000002dff92df012dffb6ffc16fffb7ffd16ffdbfffd97ffdbfffdf7ffdfffeffffedf1f6ffc16ffc97ffd96ffdb7ffdf7ffdbffedf012dfffeffc12dfffeffc16ffff7ffd0000fb7fe000004bffedbff05bffeffff45fff6ffff45fff7fffb7dfff7fffbffffbfffdfff7dbff0dfff65fff6dfff7dfff7fffbffffb7fffbff05bfffdfff45bfffdfff45fffefffb400006fffb000016fffbfffd17ffdfffed17ffdfffed07feffff6ffffeffff7ffdf7ffdb7ffd37ffd87fedf7ffdfffeffffeffff7ffdf6ffff7ffd17fffb7ffd17fffbffed07fedbffe9000003ff6f80005fff7fffb41ffbfffda41ffbfffda407dbffedfff7dfff6dffb4dfff49ffb41ffb7c7dbffffbfffdfff7dfffedfff4dfffedffb45fff6fffb41ffb6ffda407da4ffda0000003edff80007feffff6901f6fffb4801f6ffdb480037ffda7fed37fed25f6907fed01f6901f6ffc37ffdf7fffb7fed37ffda7fed07feda5f6907fed3ff6901f692fb48003480fb480000001bffe80007dbff6d2000d3ff690000d2fb4900001ffb487da417da400d2007da400d2000dfff41ffb4dffb697da41ffb487da407da480d2007da43ed2000d200690000100069000000000ffda000034bed24000043ed20000040690000001f6900348003480004000348000400007fed01f6905f692034801f690034800348000400034801a400004000200000000020000000000fb480000101a400000001a400000000200000000d2000100001000000000100000000007da400d2000d200010000d20001000010000000001000080000000000000000000000000000006900000000080000000008000000000000000000400000000000000000000000000000034800040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4425 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4425 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [7, 10, 11, 12, 13, 14, 15, 16]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [17, 18, 19, 20, 21, 22, 23, 24]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [25, 26, 27, 28, 30, 33, 47, 64]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [66, 67, 68, 70, 84, 101, 104, 106]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [107, 108, 110, 124, 141, 144, 146, 147]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [148, 149, 150, 161, 178, 181, 201, 218]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [232, 238, 252, 255, 258, 272, 274, 275]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [278, 292, 295, 296, 297, 298, 309, 312]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [318, 332, 349, 369, 386, 400, 406, 409]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [426, 440, 442, 443, 444, 446, 463, 466]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [480, 482, 483, 484, 486, 503, 517, 520]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [522, 523, 524, 525, 526, 537, 540, 543]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [557, 559, 560, 562, 563, 564, 565, 566]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [567, 568, 569, 571, 572, 573, 574, 575]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [576, 577, 578, 579, 580, 582, 583, 597]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [603, 604, 605, 606, 607, 608, 609, 610]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [611, 612, 613, 614, 615, 616, 617, 618]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [620, 634, 651, 654, 656, 657, 658, 659]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [660, 671, 688, 691, 693, 694, 696, 697]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [698, 699, 700, 711]
theorem t19 : g19.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19]
#print axioms ok
end SevenProof.SerialCore156
