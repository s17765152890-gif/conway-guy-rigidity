import MaskPilot
namespace SevenProof.SerialCore318
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 570, 581, 587, 592, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000010020870000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000400821c00000000400821c438e7c000000000400000000000000400821c00000000000000000000000000000040000000000000000000000000000000000000100208700000000100208710e39f00000208710e39f73efbe000100208700000000100208710e39f000000000100000000000000100208700000000000000000000000000000000400821c438e7c00000821c438e7dcfbef8010438e7dcfbfffdf7df0821c438e7c00000821c438e7dcfbef8000400821c00000000400821c438e7c0000000000000000000000000000208710e39f73efbe00410e39f73effff7df7c21c73effff7ffffefbf70e39f73efbe00410e39f73effff7df7c208710e39f00000208710e39f73efbe000000000000000000000000010438e7dcfbfffdf7df0871cfbfffdfffffbefdc39f7dfffffffffdffefdcfbfffdf7df0871cfbfffdfffffbefdc38e7dcfbef8010438e7dcfbfffdf7df00000000000000000000000021c73effff7ffffefbe70e7df7fffffffff7ffbf73efffffff7fffff7fffff7ffffefbf70e7df7fffffffff7ffbf73effff7df7c21c73effff7ffffefbe700000000000000000000000439f7dfffffffffdf7ce1cfbefffffdfffffdfffffdffffffef9dfbffdfffffffffdffefdcfbffffffdfffffdfffffdfffffbef9c39f7dfffffffffdf7ce10000000000000000000000073efbfffff7fffbe71c21f7df7fffbe77efff7fffffffff7df3877efbfffff7fffff7fffff7ffffffbe77efff7fffffffff7df3873efbfffff7fffbe71c20000000000000000000000007df7dfffef9df38e10400fbef9df38e1dfbefffffdfffef9c7087df7dfffef9dfbffdfffffffffdf7ce1dfbefffffdfffef9c7087df7dfffef9df38e10400000000000000000000000003efbe77ce3847082000007ce38470821f7df7fffbe77ce3841003efbe77ce3877efbfffff7fffbe71c21f7df7fffbe77ce3841003efbe77ce384708200000000000000000000000000001f38e11c20801000000001c208010000fbef9df38e11c20800001f38e11c2087df7dfffef9df38e10400fbef9df38e11c20800001f38e11c208010000000000000000000000000000000070820040000000000000040000000007ce38470820040000000070820040003efbe77ce3847082000007ce3847082004000000007082004000000000000000000000000000000000000010000000000000000000000000000001c208010000000000000010000000001f38e11c20801000000001c20801000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000070820040000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4745 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4745 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [20, 33, 40, 44, 45, 51, 80, 104]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [128, 151, 157, 163, 164, 168, 169, 170]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [171, 175, 176, 182, 188, 228, 234, 240]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [241, 245, 246, 247, 248, 250, 251, 252]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [253, 254, 255, 256, 257, 258, 259, 260]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [261, 262, 263, 264, 265, 266, 267, 268]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [269, 270, 271, 272, 273, 274, 275, 276]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [277, 278, 279, 280, 281, 282, 283, 284]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [286, 287, 288, 289, 290, 291, 292, 293]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [294, 295, 296, 297, 298, 299, 300, 301]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [302, 303, 304, 305, 306, 307, 308, 309]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [310, 311, 312, 313, 314, 315, 316, 317]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [318, 319, 320, 321, 322, 323, 324, 325]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [326, 327, 328, 329, 330, 331, 332, 333]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [334, 335, 336, 337, 338, 339, 340, 341]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [342, 346, 347, 353, 359, 382, 399, 405]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [406, 410, 411, 412, 416, 417, 418, 419]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [421, 422, 423, 424, 430, 436, 442, 459]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [465, 466, 470, 477, 490, 530, 536, 542]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [543, 547, 548, 549, 554, 561, 567, 614]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [638, 667, 673, 674, 678, 685, 698]
theorem t20 : g20.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20]
#print axioms ok
end SevenProof.SerialCore318
