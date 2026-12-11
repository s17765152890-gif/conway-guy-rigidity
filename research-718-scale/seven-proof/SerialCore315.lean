import MaskPilot
namespace SevenProof.SerialCore315
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 570, 581, 587, 590, 592, 593]
def d : Nat := 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000001002096000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000040000000000000040082580000000040082584b2df0000000000400000000000000400825800000000000000000000000000000040000000000000000000000000000000000000100209600000000100209612cb7c00000209612cb7d6fbff0000100209600000000100209612cb7c00000000010000000000000010020960000000000000000000000000000000040082584b2df00000082584b2df5beffc00104b2df5beffdffffd0082584b2df00000082584b2df5beffc000040082580000000040082584b2df00000000000000000000000000000209612cb7d6fbff000412cb7d6fbff7ffff402596fbff7ffffffffb612cb7d6fbff000412cb7d6fbff7ffff40209612cb7c00000209612cb7d6fbff00000000000000000000000000104b2df5beffdffffd00965beffdffffffffed84b7dfffffffffffdf6df5beffdffffd00965beffdffffffffed84b2df5beffc00104b2df5beffdffffd00000000000000000000000002596fbff7ffffffffb412df7fffffffffff7db7d6fffffffff7fefb6fbff7ffffffffb612df7fffffffffff7db7d6fbff7ffff402596fbff7ffffffffb40000000000000000000000004b7dfffffffffffdf6905bffffffffdffbedbeffdffffffffed7db7dfffffffffffdf6df5bffffffffdffbedbeffdffffffffed04b7dfffffffffffdf6900000000000000000000000016fffffffff7fefb4d2017ffff7fefb5f6df7fffffffffff7da436fffffffff7fefb6fbff7ffffffffb5f6df7fffffffffff7da416fffffffff7fefb4d200000000000000000000000005ffffdffbed7da6904001ffbed7da690dbffffffffdffbed34805ffffdffbed7db7dfffffffffffdf690dbffffffffdffbed34805ffffdffbed7da6904000000000000000000000000007fefb5f69a43482000001f69a43482017ffff7fefb5f69a410007fefb5f69a436fffffffff7fefb4d2017ffff7fefb5f69a410007fefb5f69a43482000000000000000000000000000007da690d20801000000000d2080100001ffbed7da690d208000007da690d20805ffffdffbed7da6904001ffbed7da690d208000007da690d208010000000000000000000000000000000034820040000000000000040000000001f69a4348200400000000348200400007fefb5f69a43482000001f69a43482004000000003482004000000000000000000000000000000000000010000000000000000000000000000000d2080100000000000000100000000007da690d20801000000000d20801000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000034820040000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4741 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4741 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [24, 30, 33, 36, 42, 44, 47, 84]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [95, 101, 104, 107, 113, 124, 161, 164]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [166, 167, 168, 169, 170, 172, 173, 175]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [178, 184, 232, 238, 241, 243, 244, 246]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [247, 248, 249, 250, 251, 252, 253, 254]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [255, 256, 257, 258, 259, 260, 261, 262]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [263, 264, 265, 266, 267, 268, 269, 270]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [271, 272, 273, 274, 275, 276, 277, 278]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [279, 280, 281, 282, 283, 284, 286, 287]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [288, 289, 290, 291, 292, 293, 294, 295]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [296, 297, 298, 299, 300, 301, 302, 303]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [304, 305, 306, 307, 308, 309, 310, 311]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [312, 313, 314, 315, 316, 317, 318, 319]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [320, 321, 322, 323, 324, 325, 326, 327]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [328, 329, 330, 331, 332, 333, 334, 335]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [336, 337, 338, 339, 340, 341, 342, 343]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [344, 346, 349, 386, 397, 403, 406, 408]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [409, 412, 414, 415, 417, 418, 419, 420]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [421, 422, 423, 424, 426, 446, 457, 463]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [466, 468, 474, 477, 480, 486, 534, 540]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [543, 545, 546, 548, 549, 551, 554, 557]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [605, 611, 614, 617, 623, 634, 671, 674]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [676, 682, 685, 688, 694]
theorem t22 : g22.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22]
#print axioms ok
end SevenProof.SerialCore315
