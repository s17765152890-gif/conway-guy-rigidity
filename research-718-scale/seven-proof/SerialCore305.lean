import MaskPilot
namespace SevenProof.SerialCore305
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 550, 570, 587, 590, 592, 594]
def d : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000010000100009500000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000004000000000400004000254000400025400254012f540000000004000000000400004000254000000000000000000000000000000400000000000000000000000000000000100001000095000100009500095004bd50095004bd504bd505efd40001000095000100009500095004bd50000000001000000000100001000095000000000000000000000040000400025400254012f540254012f5412f5417ff512f5417ff557bf515ffd400254012f540254012f5412f5417bf500004000254000400025400254012f54000000000000000100009500095004bd504bd505ffd44bd505ffd45ffd45fff55efd55fffd57ff515fbd504bd505ffd44bd505ffd55efd457ff500095004bd50095004bd504bd505efd400000000004000254012f5412f5417ff517ff517ffd57bf517ffd57ffd57fff55fff55ffff57ef5557ff517ff517ffd57bf557fff55ffd457ef5412f5417ff512f5417ff517bf515ffd400000000095004bd505ffd45efd45fff55fff55fffd57ff55fffd57ffd57fffd5fffd5ffff55efd45fff55fff55fffd57ffd57fffd5fbd555ffd45ffd45fff55efd45fff557ff515fbd0000000012f5417bf517ffd55ffd57fff55fff55fff457ef55ffff57fff57fffd57ffd57fff55ffd57fff55fff55ffff57fff57fffd57bf517ffd57ffd57fff55ffd55fff457ef4157a4000000005efd457ff557ffd15fbd57ffd15ffd15ffd555efd5ffff55fff55fffd57ffd57ffd15fbd57fffd5fffd5ffff55fff55fffd57ff55fffd57ffd57ffd15fbd15ffd055e9005480000000015ffd457ef457ff4157a457ff4157a4157bf515ffd57fff557ef55fff457ff457ff5557bf57fffd57ffd57fff55fff55fff457ef55fff457ff457ff4157a4157a401520001000000000015fbd055e9055e900548055e9005480057ff515fbd55ffd055e915ffd055e9055efd457ff55fffd55fbd57ffd15ffd15ffd055e915ffd055e9055e900548005480004000000000000000157a401520015200010001520001000057ef4157a4157a401520157a401520015ffd457ef557ff4157a457ff4157a4157a401520157a40152001520001000010000000000000000000000548000400004000000000400000000055e900548005480004000548000400015fbd055e9055e900548055e9005480054800040005480004000040000000000000000000000000000000010000000000000000000000000000001520001000010000000001000000000157a401520015200010001520001000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000054800040000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4711 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4711 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [6, 8, 10, 12, 28, 30, 32, 34]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [48, 50, 52, 54, 72, 74, 76, 92]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [94, 96, 114, 116, 118, 120, 125, 132]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [134, 136, 137, 138, 140, 154, 156, 158]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [160, 174, 176, 178, 180, 196, 198, 200]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [202, 214, 216, 218, 220, 222, 236, 238]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [239, 240, 242, 244, 251, 256, 258, 259]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [260, 261, 262, 264, 266, 268, 273, 275]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [276, 278, 279, 280, 281, 282, 283, 284]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [286, 287, 288, 289, 290, 291, 292, 293]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [294, 295, 296, 297, 298, 299, 300, 301]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [302, 303, 304, 305, 306, 307, 308, 309]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [310, 311, 312, 314, 319, 326, 328, 330]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [331, 332, 334, 336, 348, 350, 352, 354]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [356, 370, 372, 373, 374, 376, 378, 385]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [390, 392, 394, 396, 410, 412, 413, 414]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [416, 418, 430, 432, 434, 436, 438, 450]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [452, 454, 456, 458, 460, 462, 467, 474]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [476, 478, 496, 498, 500, 502, 516, 518]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [520, 522, 538, 540, 542, 544, 558, 560]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [562, 564, 578, 580, 582, 584, 586, 598]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [600, 602, 604, 622, 624, 626, 642, 644]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [646, 664, 666, 668, 670, 684, 686, 688]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [690, 706, 708, 710, 712]
theorem t23 : g23.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23]
#print axioms ok
end SevenProof.SerialCore305
