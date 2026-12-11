import MaskPilot
namespace SevenProof.SerialCore260
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 581, 587, 590, 592, 593]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000400000000000000000825800000000000000000000000000000040000000000000000000000000000000000004000000000000000000200000000000000000412c000000000000000209600000000000200412cb7c00000000010000000000000000020960000000000000001000000000000001002096000000000000000104b0000000000010020965be000000000080104b2df00000000104b0965beffc000000082580000000000080104b2df000000000040082580000000000082584b2df000000000040082596f80000000082584b2df7fe0000000412c2596fbff00040082596fadf7ffff40200412cb7c00000000412c2596fbff0000000209612cb7c00000000412cb7d6fbff0000000209612cb7dff800000412cb7d6fbffffa010020965beb7dffffd209612cb7dffbfffffed04b0965beffc0000020965beb7dffffd0000104b2df5beffc0000000965beffdffffd0000104b2df5beffffe80400965beffdffffff682584b2df7feffffffb4b2df5befffffffff7da596fadf7ffff400004b2df7feffffffb40002596fbff7ffff40000412df7ffffffffb40002596fbff7fffffda09612df7fffffffffed2cb7d6fbffffffffdf796fbff7fffffdffbed3cb7dffbfffffed000096fbffffffffdf690004b7dffffffffed0000965bffffffffff690004b7dffffffffefb4b2df5bffffffffff7de5beffdffffff7fefb4f7dffffffffffb5f69a5befffffffff7da40012dffffffffffb4d200016fffffffff7da40012df7ffffffffbed200016ffffffbff7da796fbff7fffffdffbed3df7ffffffffbed7da696ffffffffffdf690d20b7fffffdffbed3480005bffffffffdf690400005ffffdffbed3480005bfffffeffdf69a400005ffffdf6bed34b7dffffffffefb5f69a5bfffffeffdf69a43482dffffff7fefb4d200402ffffefb5f69a41000017ffff7fefb4d200000007fefb5f69a41000017ffff7dafb4d208000007fefb4d21a416ffffffbff7da690d2097ffff7dafb4d2080100bffffbed7da6904000003ff7da690d2080000001ffbed7da6904000000007da690d2080000001ffbed3486904000000007da690400805ffffdf6bed3482004001ffbed34869040000000ffdf69a43482000000003ed34820040000000001f69a434820000000000034820040000000001f69a4100200000000000348200000007fefb4d21a41000000001f69a410020000000000fb4d20801000000000001a410000000000000000d208010000000000000010000000000000000d2080000000000000000100000000007da690400800000000000d20800000000000000069040000000000000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000034820000000000000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4604 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4604 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [13, 24, 30, 33, 35, 36, 41, 47]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [90, 93, 95, 101, 104, 106, 107, 110]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [112, 113, 115, 118, 124, 161, 167, 170]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [172, 173, 175, 176, 177, 178, 179, 180]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [181, 182, 183, 184, 185, 186, 187, 189]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [190, 192, 195, 238, 241, 243, 244, 247]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [249, 250, 252, 253, 254, 255, 256, 257]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [258, 259, 260, 261, 262, 263, 264, 265]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [266, 267, 269, 272, 309, 315, 318, 320]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [321, 323, 324, 325, 326, 327, 328, 329]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [330, 331, 332, 333, 334, 335, 337, 338]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [340, 343, 349, 386, 392, 395, 397, 398]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [400, 401, 402, 403, 404, 405, 406, 407]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [408, 409, 410, 411, 412, 413, 414, 415]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [417, 420, 446, 457, 463, 466, 468, 469]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [474, 475, 477, 480, 486, 497, 523, 534]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [540, 543, 545, 546, 551, 557, 600, 603]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [605, 611, 614, 616, 617, 620, 622, 623]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [625, 628, 671, 677, 680, 682, 683, 685]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [686, 687, 688, 691, 693, 694, 696, 697]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [698, 699, 700, 702, 705]
theorem t20 : g20.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20]
#print axioms ok
end SevenProof.SerialCore260
