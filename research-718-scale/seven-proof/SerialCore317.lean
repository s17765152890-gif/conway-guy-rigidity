import MaskPilot
namespace SevenProof.SerialCore317
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 570, 581, 587, 590, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000010020930000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000400824c00000000400825c49a6dc000000000400000000000000400824c0000000000000000000000000000004000000000000000000000000000000000000010020930000000010020971269b7000002097126bff36fbf600010020930000000010020971269b7000000000100000000000000100209300000000000000000000000000000000400825c49a6dc00000825c49affcdbefd801049affcdffffdfffd90825c49a6dc00000825c49affcdbefd8000400824c00000000400825c49a6dc00000000000000000000000000002097126bff36fbf6004126bff37ffff7fff6424d77ffff7fffffffb7526bff36fbf6004126bff37ffff7fff6420971269b7000002097126bff36fbf600000000000000000000000001049affcdffffdfffd90934dffffdfffffffedd49bffffffffffffdfeffcdffffdfffd90935dffffdfffffffedd49affcdbefd801049affcdffffdfffd900000000000000000000000024d37ffff7fffffffb6526df7ffffffffff7fbff37ffffffff7ffff77ffff7fffffffb7526fffffffffffff7fbff37ffff7fff6424d37ffff7fffffffb640000000000000000000000049b7dffffffffffdf6c94dbfffffffdffffddffffdffffffffd9ffbfdffffffffffdfeffcdffffffffdffffddffffdfffffffed949b7dffffffffffdf6c900000000000000000000000136ffffffff7ffff6592137fff7ffff67feff7ffffffffffffb2576ffffffff7ffff77ffff7ffffffff67feff7ffffffffff7db2536ffffffff7ffff65920000000000000000000000004dfffdffffd9ffac90400dfbed9ffac95dbfffffffdffffdd6484dfffdffffd9ffbfdffffffffffffec95dbfffffffdffffd96484dfffdffffd9ffac904000000000000000000000000037efb67feb2474820000076cb247482137fff7ffff67feb2410037efb67feb2576ffffffff7ffff7592137fff7ffff67feb2410037efb67feb24748200000000000000000000000000001db2c91d208010000000019208010000dfbed9ffac91d20800001db2c91d2084dfffdffffd9ffac90400dfbed9ffac91d20800001db2c91d2080100000000000000000000000000000000648200400000000000000400000000076cb24748200400000000648200400037efb67feb2474820000076cb2474820040000000064820040000000000000000000000000000000000000100000000000000000000000000000019208010000000000000010000000001db2c91d20801000000001920801000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000064820040000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4743 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4743 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [22, 31, 42, 43, 46, 82, 102, 106]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [126, 159, 162, 165, 166, 168, 170, 171]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [173, 174, 177, 180, 186, 230, 236, 239]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [242, 243, 245, 246, 248, 249, 250, 251]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [252, 253, 254, 255, 256, 257, 258, 259]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [260, 261, 262, 263, 264, 265, 266, 267]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [268, 269, 270, 271, 272, 273, 274, 275]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [276, 277, 278, 279, 280, 281, 282, 283]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [284, 286, 287, 288, 289, 290, 291, 292]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [293, 294, 295, 296, 297, 298, 299, 300]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [301, 302, 303, 304, 305, 306, 307, 308]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [309, 310, 311, 312, 313, 314, 315, 316]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [317, 318, 319, 320, 321, 322, 323, 324]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [325, 326, 327, 328, 329, 330, 331, 332]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [333, 334, 335, 336, 337, 338, 339, 340]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [341, 342, 344, 345, 348, 351, 384, 404]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [407, 408, 410, 413, 414, 416, 417, 419]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [420, 421, 422, 424, 425, 428, 444, 464]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [467, 468, 479, 488, 541, 544, 545, 547]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [548, 552, 556, 559, 612, 616, 636, 672]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [675, 676, 687, 696]
theorem t20 : g20.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20]
#print axioms ok
end SevenProof.SerialCore317
