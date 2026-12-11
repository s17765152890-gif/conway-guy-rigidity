import MaskPilot
namespace SevenProof.SerialCore255
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 570, 587, 590, 592, 593]
def d : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000100000000000000100009600000000000000000000000000000010000000000000000000000000000000000001000000000000000000080000000000000080004b00000000000004000258000000004008258012df000000000040000000000000040002580000000000000004000000000000004000258000000000000200012c00000000200412c0096f80000001002096004b7c00000209612cb7c05bff00001000096000000001002096104b7c0000000001000096000000001000096004b7c000000080104b0025be00000104b0965be12dff8000082584b2df016ffc80104b2df5beffc17ffd008258012df00000082584b2df596ffc00004000258012df0004000258412df096ffc0000412c2596f80b7fe40002596fadf7fe5bffe80412cb7d6fbff05fff6c2596fbff7ffff41ffb612cb7c05bff200012cb7d6fbff7dfff400096004b7c05bff0096104b7d65bff2dfff4000965beb7dff82fffb6104b7dffbffffb7ffdb0965beffdffffd07fedbeb7dffffffffed05f6df5beffc17ffdb0025beffdffffffffed8012df016ffc17ffd12df596ffdf7ffdbffed8012df7feffffe83ff6df596fffffffff69ffb6fadf7ffffffffb417df7fefffffffff7da496fbff7ffff41ffb6f84b7fffffffffff7db7c05bff05fff41ffb65bff7dfffffffb4ffdb7c05bffffffffda0bedbff7dffffffffed25f7dffbfffffeffdf7d25bffffffffdf7fedbe82dffffffffed01f6dff96fffffffdf7fed36ffc17ffd07fed01f6df7fffffffffff690fb6ffc17ffff7fefb492df7ffffffffbff7df416fffffffff7dafb6ffcb7ffffffffb4d7db7fe0bffffbff7da400dbffedfff7dffb4d7da45fff41ffb407da400dbffffffffdffbed2006dfff41ffbed7db7d05bffffffffdf6bedbff05ffffdffbed3486dfff6ffffeffdf690436fffa0ffdf6bed3480017ffda7fed35f690434807fed01f69003480017ffdf7fefb5f69a400027fed01f69a436ffc17ffff7fefb4d21b7ffd07fefb5f69a4100bffed3ff7dafb4d200013ff680fb4d21a4100001ffb487da410d200010007da400d2000100001ffb4d7da690d208000007da400d20805fff41ffbed7da6904009ffb407da690d2080000ffda43ed3486904000003ed20069040080000001f690034800040000000034800040000000001f6904348200400000000348000400007fed01f69a43482000001f690034820040000000fb4801a41002000000001a400020000000000000d200010000000000000010000000000000000d2000100000000000000100000000007da400d20801000000000d20001000000000000069000080000000000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000034800040000000000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4593 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4593 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [13, 24, 30, 36, 38, 39, 41, 42]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [44, 47, 84, 90, 101, 104, 107, 113]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [115, 116, 117, 118, 119, 121, 124, 161]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [164, 166, 167, 168, 169, 170, 171, 172]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [178, 181, 184, 195, 196, 198, 201, 232]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [238, 249, 252, 254, 255, 258, 261, 272]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [273, 274, 275, 276, 278, 292, 294, 295]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [296, 297, 298, 309, 312, 314, 315, 316]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [317, 318, 319, 320, 326, 329, 332, 338]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [386, 389, 391, 392, 394, 395, 396, 397]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [403, 406, 409, 420, 421, 422, 423, 424]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [426, 446, 457, 463, 466, 468, 469, 471]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [472, 474, 475, 477, 480, 486, 523, 534]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [540, 546, 548, 549, 551, 552, 554, 557]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [600, 603, 605, 611, 614, 617, 628, 629]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [631, 634, 671, 674, 676, 677, 680, 682]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [688, 691, 694, 705, 706, 707, 708, 709]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [711]
theorem t17 : g17.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17]
#print axioms ok
end SevenProof.SerialCore255
