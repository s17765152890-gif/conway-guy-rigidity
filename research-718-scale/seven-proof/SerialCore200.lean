import MaskPilot
namespace SevenProof.SerialCore200
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 550, 581, 587, 592, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000040000400821c0000000000000000000000000000004000000000000000000000000000020000000410e0000000000000000000000000000002000000000000000000000001000010020870208710e39f000000000000000000010000100208700000000000000000080000001043810020871cf8000000000000000000080000001043800000000000000000400821c0821c4b8f7c38e7dcfbef80000000040000400821c0821c438e7c00000000000000410e0400825c7be1c438e7df7c0000000020000000410e0000821c73e00000000000000208712e3df0e3df7fefff3effff7df7c0010020870208710e3df0e39f73efbe0000000010020971ef8712ebff7ff9f73efbefbe000001043800020871cf8010e39f7df0000000008010438f7dffbffefbffffffffdfffffbef9c821c438f7c38e7dcfbffcfbfffdf7df000400821c4baffdfff7dffffffffeffdf7df7ce000821c73e00438e7df7c21cfbefbef800000410e21c7beffffffffffffffffffffffff7df794e39f73efff3effff7ffff7ffffefbe7208710e3df7fffffffffffffffffffffefbef9c2010e39f7df0873efbefbe39f7df7df380020871cfb9f7ffffffffffffffffffffdfffef9cf79cfbfffdffffdffffffffffffffdf7de538e7dcfbffffffffffffffffffffeffdf7ce384021cfbefbef8e7df7df7ce3efbefbe7080438e7df7fefffffffffffffffffffffbe77ce394f7df7ffffffffffffff7ffff7fffbe73de73effff7ffffffffffffffffffffdf3be71c2080039f7df7df38fbefbef9c21f7df38e100873efbeffffffffffffffffffffffdf78e11c209cfbefffffdffffdfffef9ffef9df38e53df7dfffffffffffffffffffffffefbc708e104000003efbefbe7087df7ce38400f9c7082000e7df7df7fefffffffff7dfff7feba47082004001f7df7fffbe7ffbe77ce387de384708273efbfffff7ffffffffbefffbff7de3841002000000001f7df38e1003e71c2080003841000000fbefbef9df3ffdffae91c3ef1d20801000000000fbef9df38e1f78e11c2081c208010007df7dfffef9ffeffdf78e1f78e91c20800000000000000f9c70820000e10400000008000000007df7ce38470fbc74820040e104000000000000007ce38470820708200400004000000003efbe77ce387de3a47082070820040000000000000000038410000000200000000000000000003e71c208010384100000002000000000000000001c208010000100000000000000000001f38e11c2081c20801000010000000000000000000000008000000000000000000000000000000e104000000080000000000000000000000000000400000000000000000000000000000070820040000400000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4500 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4500 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [3, 9, 15, 16, 20, 21, 22, 28]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [34, 40, 46, 52, 53, 57, 58, 59]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [60, 62, 63, 64, 65, 66, 67, 68]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [69, 71, 72, 73, 74, 78, 79, 80]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [84, 85, 91, 97, 108, 194, 200, 201]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [205, 211, 212, 216, 217, 218, 222, 223]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [225, 227, 228, 233, 239, 245, 305, 325]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [342, 348, 349, 353, 354, 359, 364, 365]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [369, 370, 376, 393, 479, 485, 486, 490]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [496, 497, 501, 502, 503, 507, 508, 509]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [512, 513, 514, 515, 516, 518, 519, 520]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [521, 522, 523, 524, 525, 526, 527, 528]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [529, 530, 534, 535, 541, 547, 553, 559]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [565, 566, 571, 572, 578, 584, 596, 602]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [603, 607, 608, 609, 610, 612, 613, 614]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [615, 621, 627, 633, 634, 638, 639, 640]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [644, 645, 646, 647, 649, 650, 651, 652]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [653, 654, 655, 656, 658, 659, 660, 661]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [665, 666, 672, 678, 684]
theorem t18 : g18.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18]
#print axioms ok
end SevenProof.SerialCore200
