import MaskPilot
namespace SevenProof.SerialCore179
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 581, 587, 592, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000400000000000000400821c0000000000000000000000000000004000000000000000000200000000000000000410e0000000000000000000000000000002000100000000000000100208700000000000208710e39f000000000100000000000000100208700000000000000010438000000000010020871cf80000000008000000000000000010438821c00000000000821c438e7c000008010438e7dcfbef8000400821c00000000000821c438e7c000000000400821c73e00000400821c438e7df7c000000410e00000000000000821c73ee39f00000200410e39f73efbe00410e21c73effff7df7c208710e39f00000000410e39f73efbe000100208710e39f7df00208710e39f73efbefbe00020871cf80000000008010e39f7dffbef8010438871cfbfffdf7df0871cfb9f7dfffffbef9c38e7dcfbef8000400871cfbfffdf7df0821c438e7dcfbefbef8438e7dcfbeffdf7df7ce00438e7df7c000000410e21cfbefffffdf7c21c73ee7df7ffffefbe78e7df7fefbfffff7df3c73effff7df7c208710e7df7ffffefbe70e39f73efbff7df7df3c73effff7dfffefbef9c20873efbefbe00020871cfb9f7dfffffbef9e39f7dffbefffffdf7cf3efbfffff7dfffef9c79f7dfffffbef9c38e7dcfbefffffdf7cf1cfbfffdf7fffbefbe79f7dfffffbeffdf7ce38400e7df7df7ce00438e7df7fefbfffff7df3cfbefbfffdf7fffbe71e7df7ffffefbe77ce3873efbfffff7df3c73effff7dfffffbef9e7df7ffffefbff7df38f3efbfffff7df3be71c208000fbefbef9c20873efbeffff7dfffef9c79f7df7dffbef9df38e1cfbefffffdf7ce11c2087df7dfffef9c79f7dfffffbeffdf7ce3cfbefffffdf7cef9c7087df7ffffefbe708e1040000007df7ce38400e7df7df7fefbe77ce3843efbefbe77ce38470821f7df7fffbe71c20040003efbe77ce3873efbfffff7df3be71c21f7df7fffbe71c23841003efbff7df38e10020000000003e71c208000fbefbef9df38e11c20801f7df38e11c208010000fbef9df38e10400000001f38e11c2087df7dfffef9c708e10400fbef9df38e10400800001f38ef9c708200000000000000e1040000007df7ce384708200400000f9c70820040000000007ce38470820000000000070820040003efbe77ce3841002000007ce384708200000000000708238410000000000000000020000000003e71c208010000000000038410000000000000001c208010000000000000010000000001f38e11c20800000000001c2080100000000000000100008000000000000000000000000000000e104000000000000000008000000000000000000400000000000000000000000000000070820040000000000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4460 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4460 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [3, 9, 15, 16, 20, 21, 22, 23]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [24, 25, 26, 27, 28, 29, 31, 32]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [33, 34, 38, 39, 40, 44, 45, 51]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [57, 68, 74, 97, 103, 109, 110, 115]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [116, 122, 128, 134, 151, 157, 174, 180]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [181, 185, 186, 187, 192, 193, 199, 205]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [228, 234, 240, 241, 245, 251, 252, 256]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [257, 258, 262, 263, 264, 265, 269, 270]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [276, 282, 305, 311, 317, 318, 323, 324]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [325, 329, 330, 336, 353, 359, 382, 388]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [394, 395, 400, 401, 407, 413, 436, 442]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [453, 459, 465, 466, 470, 471, 472, 477]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [478, 484, 490, 513, 519, 525, 526, 530]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [536, 537, 541, 542, 543, 547, 548, 549]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [552, 553, 554, 555, 556, 558, 559, 560]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [561, 562, 563, 564, 565, 566, 567, 568]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [569, 571, 572, 578, 584, 596, 602, 603]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [607, 608, 609, 610, 612, 613, 614, 615]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [616, 618, 619, 620, 621, 625, 626, 632]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [638, 644, 661, 667, 684, 690, 691, 695]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [696, 697, 702, 703, 709, 715]
theorem t20 : g20.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20]
#print axioms ok
end SevenProof.SerialCore179
