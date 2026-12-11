import MaskPilot
namespace SevenProof.SerialCore171
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 570, 587, 590, 592, 593]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000010000000000000010000960000000000000000000000000000001000000000000000000080000000000000080004b000000000000000000000000000000080004000000000000004000258000000004000258012df00000000004000000000000004000258000000000000200012c00000000200412c0096f8000000000200000000000000200012c0096000000001000096004b7c001002096104b7c05bff00001000096000000001000096004b7c000000080104b0025be00000104b0965be02dff8000080004b00000000080004b0025be12df0004008258012df016ffc82584b2df596ffc17ffd000258012df0004000258412df096ffc0000412c2596f80b7fe40002596fadf7fe0bffe80012c0096f800000012c2096f84b7fe5bff209612cb7c05bff25fff6cb7d6fbff7dfff41ffb6004b7c05bff0096104b7d65bff2dfff4000965beb7dff92fffb6004b7dffbffffa0ffdb0025be02dff80000825beb2dff96fffb7ffdb2df5beffc17ffdb7fedbeffdffffffffed81f6df016ffc17ffd12df596ffdf7ffdbffed8012df7feffffedbff6df096fffffffff680fb6f80b7fe0bffe80012cb7fefbffedfff6dffb6fbff7ffff41ffb6ffdb7fffffffffff7db7c0dbff05fff41ffb65bff7dfffffffb6ffdb7c05bffffffffdb7fedbff2dfffffffbed2006dff82fffa0ffdb0025befffffffda7fedbff6dffffffffed01f6dffb6fffffffdf7fed36ffc17ffd07fed81f6df7fffffffffff6dffb6ffc17ffff7fefb6ffdb7ffdbffefbff69a4000bffe83ff680fb6f80b7ffffffffb487db7fedbffffbff7da400dbffedfff7dffb4d7da45fff41ffb407db7c0dbffffffffdffbedbff6dfff41ffbed7da6dfff6fffb4ffda6bed2080000ffda03ed2006dff82ffffeffdf690036fffa4ffdf6bed3480017ffda7fed35f690434807fed01f690036ffc17ffdf7fefb5f69b7ffd27fed01f69a434827fed3ff690fb4821a40000000fb4801a4000bffe83ff7dafb4d200013ff680fb4d21a4100001ffb487da410d200010007da400d20005fff41ffb4d7da690d209ffb407da400d208010007da43ed20069000080000000069000080000ffda03ed3486904000003ed20069040080000001f6900348000400000000348000400007fed01f69043482004001f690034800040000000034801a400020000000000000020000000000fb4801a41002000000001a400020000000000000d2000100000000000000100000000007da400d20001000000000d20001000000000000001000080000000000000000000000000000006900008000000000000008000000000000000000400000000000000000000000000000034800040000000000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4445 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4445 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [7, 9, 10, 11, 12, 13, 24, 27]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [30, 31, 32, 33, 34, 35, 36, 37]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [38, 39, 41, 42, 44, 47, 53, 84]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [87, 89, 90, 101, 104, 107, 118, 121]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [124, 161, 164, 166, 167, 168, 169, 170]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [171, 172, 178, 181, 184, 195, 198, 201]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [232, 238, 249, 252, 254, 255, 258, 261]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [272, 273, 274, 275, 276, 278, 292, 294]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [295, 296, 297, 298, 309, 312, 315, 316]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [317, 318, 319, 320, 326, 329, 332, 338]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [386, 389, 392, 403, 406, 409, 420, 421]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [422, 423, 424, 426, 446, 457, 463, 466]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [469, 480, 483, 486, 500, 503, 517, 523]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [534, 537, 539, 540, 543, 545, 546, 548]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [549, 551, 552, 553, 554, 555, 556, 557]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [558, 559, 560, 561, 563, 577, 579, 580]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [582, 583, 597, 599, 600, 601, 602, 603]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [604, 605, 611, 614, 617, 623, 624, 625]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [626, 627, 628, 629, 631, 634, 671, 674]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [676, 677, 679, 680, 681, 682, 688, 691]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [694, 705, 708, 711]
theorem t20 : g20.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20]
#print axioms ok
end SevenProof.SerialCore171
