import MaskPilot
namespace SevenProof.SerialCore312
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 550, 581, 587, 592, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000001000000020870000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000040000000825c000000821c00010438e7c000000000400000000040000000821c00000000000000000000000000000040000000000000000000000000000000010000000209700000020870000412ebff000410e39f0021c73efbe000000209700000020870000410e39f0000000001000000000100000002087000000000000000000000040000000821c000104baffc0010438e7c00975fffff80871cfbefc439f7df7df000104baffc0010438e7c00871cfbef8000000825c000000821c00010438e7c00000000000000000020870000410e39f0025d7ffffe021c73efbe12ffffffffd0e7df7ffff73efbefbff0025d7ffffe021c73efbf10e7df7df7c000412ebff000410e39f0021c73efbe00000000000000010438e7c00871cfbef84bffffffff439f7df7df5fffffffffdcfbffffffffdf7dfffef84bffffffff439f7dffffdcfbefbeffc00975fffff80871cfbef8439f7df7df0000000000000021c73efbe10e7df7df7d7fffffffff73efbefbff7fffffffffff7fffffffffeffff7df7d7fffffffff73efffffffff7df7fffbe12ffffffffd0e7df7df7c73efbefbe70000000000000439f7df7df1cfbefbef9dfffffffffd7df7dfffeffffffffffdfffffffffffdffbefbeffdfffffffffffdffffffffffbfffdf7df5fffffffffdcfbefbef9c7df7df7ce1000000000000073efbefbe71f7df7df385ffffffffa43effff7df7ffffffffbe77fffffffff5f7df7fffbffffffffff7fffffffffff7fefbefbe77fffffffff5f7df7df3843efbe71c2000000000000007df7df7ce10fbef9c7080fffffd74801ffbefbef9dffffdf7ce17fffffffe90fbfffdf7dffffffffef9dfffffffffd7df7df7ce17fffffffe90fbef9c70801f38e1040000000000000003efbe71c2007ce38410007feba410001f7df7df3847efbe71c203fffff5d2007fefbefbe77ffff7df385ffffffffa43efbe71c203fffff5d2007ce3841000070820000000000000000001f38e1040001c208000001d208000000fbef9c70801f38e104001ffae9040007df7df7ce11fbef9c7080fffffd74801f38e104001ffae9040001c2080000001000000000000000000000070820000000400000000040000000007ce38410000708200000074820000003efbe71c2007ce38410007feba41000070820000007482000000040000000000000000000000000000000010000000000000000000000000000001c208000000100000000010000000001f38e1040001c208000001d20800000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000070820000000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4725 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4725 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [3, 9, 20, 68, 111, 128, 134, 140]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [146, 148, 188, 192, 193, 199, 205, 211]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [217, 223, 224, 228, 229, 230, 236, 242]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [248, 254, 260, 261, 265, 266, 267, 268]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [270, 271, 272, 273, 274, 275, 276, 277]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [278, 279, 280, 281, 282, 283, 284, 286]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [287, 288, 289, 290, 291, 292, 293, 294]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [295, 296, 297, 298, 299, 300, 301, 302]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [303, 304, 305, 306, 307, 308, 309, 310]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [311, 312, 313, 314, 315, 316, 317, 318]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [319, 320, 321, 322, 326, 327, 333, 339]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [345, 351, 357, 358, 362, 363, 364, 370]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [376, 382, 388, 394, 395, 399, 400, 401]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [402, 404, 439, 441, 442, 444, 445, 446]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [447, 453, 470, 476, 482, 519, 525, 526]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [530, 572, 578, 584, 607, 650, 698, 709]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [715]
theorem t16 : g16.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16]
#print axioms ok
end SevenProof.SerialCore312
