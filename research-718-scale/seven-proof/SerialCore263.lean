import MaskPilot
namespace SevenProof.SerialCore263
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 581, 587, 592, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000400000000000000000821c00000000000000000000000000000040000000000000000000000000000000000004000000000000000000200000000000000000410e000000000000000208700000000000200410e39f0000000001000000000000000002087000000000000000100000000000000100208700000000000000010438000000000010020871cf80000000008010438e7c000000010438871cfbef8000000821c000000000008010438e7c000000000400821c00000000000821c438e7c000000000400821c73e00000000821c438e7df7c000000410e21c73efbe00400821c73ee7df7df7c200410e39f00000000410e21c73efbe000000208710e39f00000000410e39f73efbe000000208710e39f7df00000410e39f73efbefbe10020871cfb9f7df7df08710e39f7dffbefbef9c38871cfbef8000020871cfb9f7df7df00010438e7dcfbef8000000871cfbfffdf7df00010438e7dcfbefbef8400871cfbeffdf7df7ce1c438e7df7fefbefbe78e7dcfbefbfffdf7df3c73ee7df7df7c000438e7df7fefbefbe70021c73effff7df7c000410e7df7ffffefbe70021c73efbff7df7df38710e7df7dfffefbef9e39f73efbeffff7df7cf3efbff7df7dffbef9e79f7dffbefbef9c00873efbfffff7df7ce10439f7dfffffbef9c00871cfbefffffdf7ce10439f7df7fffbefbe78e7dcfbefbfffdf7df3cfbeffdf7df7fefbe79f7df7fffbefbe77ce3cfbefbfffdf7df38410e7df7ffffefbe71c20073efbfffff7df38410e7df7dfffffbef9c20073efbefbff7df3cf3efbff7df7dffbef9e7df7dfffefbef9df38f3efbeffff7df7ce11c39f7df7dffbef9c70801cfbefffffdf7ce1040007df7dfffef9c70801cfbefbeffdf7ce3840007df7df7cef9c79f7df7fffbefbe77ce3cfbefbeffdf7ce38470e7df7df7fefbe71c20043efbefbe77ce38410001f7df7fffbe71c20000003efbe77ce38410001f7df7df3be71c20800003efbe71c23873efbefbff7df38e11c21f7df7df3be71c208010fbefbef9df38e10400001f7df38e11c208000000fbef9df38e10400000001f38e11c208000000fbef9c708e10400000001f38e1040087df7df7cef9c708200400fbef9c708e1040000007df7ce384708200000000f9c70820040000000007ce38470820000000000070820040000000007ce38410020000000000070820000003efbe71c23841000000007ce38410020000000003e71c208010000000000038410000000000000001c208010000000000000010000000000000001c208000000000000000010000000001f38e10400800000000001c208000000000000000e1040000000000000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000070820000000000000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4608 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4608 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [3, 9, 20, 26, 32, 33, 38, 39]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [45, 51, 57, 74, 80, 86, 92, 93]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [97, 103, 104, 108, 109, 110, 115, 116]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [122, 128, 134, 151, 157, 163, 169, 170]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [174, 175, 176, 177, 179, 180, 181, 182]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [183, 185, 186, 187, 188, 192, 193, 199]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [205, 228, 234, 240, 241, 245, 246, 247]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [251, 252, 253, 254, 256, 257, 258, 259]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [260, 261, 262, 263, 264, 265, 269, 270]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [276, 282, 305, 311, 317, 318, 322, 323]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [324, 325, 327, 328, 329, 330, 331, 333]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [334, 335, 336, 340, 341, 347, 353, 359]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [382, 388, 394, 395, 399, 400, 401, 402]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [404, 405, 406, 407, 408, 409, 410, 411]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [412, 413, 417, 418, 424, 430, 436, 442]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [453, 459, 465, 466, 471, 472, 477, 478]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [484, 490, 501, 507, 513, 519, 530, 536]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [542, 543, 548, 549, 555, 561, 567, 584]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [596, 602, 603, 607, 613, 614, 618, 619]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [620, 625, 626, 632, 638, 644, 661, 667]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [673, 679, 680, 684, 685, 686, 687, 689]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [690, 691, 695, 696, 697, 698, 702, 703]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [709, 715]
theorem t22 : g22.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22]
#print axioms ok
end SevenProof.SerialCore263
