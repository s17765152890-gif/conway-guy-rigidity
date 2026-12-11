import MaskPilot
namespace SevenProof.SerialCore297
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 550, 570, 581, 587, 592, 593]
def d : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000010000100208600000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000004000000000400004008258000400825808218430c70000000000400000000040000400821800000000000000000000000000000040000000000000000000000000000000010000100209600010020960209612cb7c208612cb7d0c31c638e30000100209600010020960208610c31c00000000010000000001000010020860000000000000000000000400004008258082584b2df082184b2df4b2df5beffc30d75beffd8e39c71c658082584b2df082184b2df430c718e38c00004008258000400825808218430c7000000000000000010020960208612cb7d2cb7d6fbff0c35d6fbff6fbff7ffff63aff7ffff7c738e32cb7d2cb7d6fbff0c35d6fbff638e71c71960209612cb7c208612cb7d0c31c638e30000000000040082184b2df430d75beffdbeffdffffd8ebfdffffdfffffffffdf5ffffdfeffc71d75beffdbeffdffffd8ebfdffffdf1ce38cb2df4b2df5beffc30d75beffd8e39c71c6100000000208610c35d6fbff63aff7ffff7fffffffff5d7fffffffff7ffff7fbff7ffff7ffff63aff7ffff7fffffffff7d7ffff7fbff1c75d6fbff6fbff7ffff63aff7ffff5c738e30c200000010430c718ebfdffffd75fffffffffdffffdfeb8dffffdffffdffbfdffffdfffffffffd75fffffffffdffffdfeffdffffdffffd8ebfdffffdfffffffffd75ffffdfeb8c7186104000000218638e71d7ffff7fae37ffff7fefb7fefb5d71c7feff7ffff5f7fffffffff7ffff7fae37ffff7ffff7feff7ffff7fffffffff5d7fffffffff7ffff7fae37fefb5d6184308200000000431c71ce38dffbed75861ffbed7da697da698e39c7dffffdfeb8dffffdffbedffbed75c71ffbfdffffd7dfffffffffdffffdfeb8dffffdffbedffbed758617da690c2080100000000000638e31c6185f69a430821f69a43482034c71c738e37fefb5d6187fefb5f69a5f69a638e71f7ffff7fae37ffff7fefb7fefb5d6187fefb5f69a5f69a43082034820040000000000000000718610c2080d208010000d20801000018e38c718617da690c2087da690d2080d31c71ce38dffbed75861ffbed7da697da690c2087da690d2080d2080100001000000000000000000000030820040000400000000040000000001c618430820348200400034820040000638e31c6185f69a430821f69a43482034820040003482004000040000000000000000000000000000000010000000000000000000000000000000c208010000100000000010000000000718610c2080d208010000d20801000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000030820040000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4701 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4701 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [2, 4, 44, 64, 73, 84, 104, 124]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [127, 128, 129, 133, 135, 144, 164, 204]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [206, 210, 212, 232, 241, 243, 247, 248]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [249, 252, 253, 254, 258, 259, 260, 263]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [264, 265, 266, 269, 270, 271, 272, 274]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [275, 276, 277, 278, 280, 281, 282, 283]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [284, 286, 287, 288, 289, 290, 291, 292]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [293, 294, 295, 296, 297, 298, 299, 300]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [301, 302, 303, 304, 305, 306, 307, 309]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [310, 311, 312, 315, 316, 317, 318, 321]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [322, 323, 327, 328, 329, 333, 334, 338]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [339, 340, 344, 346, 366, 375, 377, 381]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [382, 383, 386, 406, 417, 423, 426, 437]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [443, 446, 448, 452, 454, 458, 459, 460]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [464, 465, 466, 477, 486, 506, 508, 514]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [554, 574, 583, 585, 589, 591, 614, 634]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [645, 654, 674, 714, 716]
theorem t16 : g16.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16]
#print axioms ok
end SevenProof.SerialCore297
