import MaskPilot
namespace SevenProof.SerialCore304
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 550, 570, 587, 590, 592, 593]
def d : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000004000040002580000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000001000000000100001000096000100009600096004b7c00000000010000000001000010000960000000000000000000000000000001000000000000000000000000000000000400004000258000400025800258012df00258012df412df016ffc00004000258000400025800258012df0000000000400000000040000400025800000000000000000000010000100009600096004b7c0096004b7c04b7c05bff04b7d05bff65bff05fff600096004b7c0096004b7d04b7c05bff00001000096000100009600096004b7c0000000000000000400025800258012df012df016ffc12df016ffc16ffc17ffd96ffd97ffdf7ffd87fedf012df016ffc12df416ffd96ffc17ffd800258012df00258012df012df016ffc00000000001000096004b7c04b7c05bff05bff05fff45bff05fff65fff65fff7dfff7dfffffffb7c7dbff05bff05fff65bff65fff7dfff61ffb7c04b7c05bff04b7c05bff05bff05fff4000000000258012df016ffc16ffc17ffd17ffd17ffd17ffd97ffdf7ffdf7ffffffefffffffdf6ffc37ffd97ffd97ffdf7ffdf7ffffffedf1f6ffc16ffc17ffd16ffc17ffd17ffd07fed0000000004b7c05bff05fff45fff45fff45fff45fff61ffb7dfffffffbfffffff7dfff7dfff4dfff65fff7dfff7dfffffffbfffffff7dbff0dfff45fff45fff45fff45fff41ffb407da40000000016ffc17ffd17ffd07fed17ffd07fed07fedf1f6fffffffdf7ffdf7ffd37ffd37ffd87fedf7ffffffefffffffdf7ffdf7ffd37ffd17ffd17ffd17ffd07fed07fed01f69003480000000005fff41ffb41ffb407da41ffb407da407dbff0dfff7dfff4dffb4dfff41ffb41ffb7c7dbfffffff7dfff7dfff4dfff4dfff41ffb45fff41ffb41ffb407da407da400d20001000000000007fed01f6901f690034801f69003480037ffd07fed37fed05f6907fed01f6901f6ffc37ffdf7ffd37fed37ffd07fed07fed01f6907fed01f6901f690034800348000400000000000000007da400d2000d200010000d2000100001ffb407da417da400d2007da400d2000dfff41ffb4dffb417da41ffb407da407da400d2007da400d2000d2000100001000000000000000000000034800040000400000000040000000001f6900348003480004000348000400007fed01f6905f690034801f69003480034800040003480004000040000000000000000000000000000000010000000000000000000000000000000d2000100001000000000100000000007da400d2000d200010000d20001000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000034800040000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4710 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4710 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [7, 10, 11, 13, 27, 33, 47, 53]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [84, 115, 121, 124, 135, 136, 137, 138]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [141, 155, 157, 158, 159, 161, 175, 177]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [178, 179, 181, 195, 197, 198, 199, 201]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [215, 217, 218, 219, 221, 235, 237, 238]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [239, 240, 241, 252, 255, 257, 258, 259]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [260, 261, 262, 263, 269, 272, 274, 275]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [277, 278, 279, 280, 281, 282, 283, 284]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [286, 287, 288, 289, 290, 291, 292, 293]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [294, 295, 296, 297, 298, 299, 300, 301]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [302, 303, 304, 305, 306, 307, 308, 309]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [310, 311, 312, 313, 315, 318, 329, 330]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [331, 332, 333, 335, 349, 351, 352, 353]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [355, 369, 371, 372, 373, 374, 375, 386]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [389, 391, 392, 393, 395, 409, 411, 412]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [413, 414, 415, 426, 429, 431, 432, 434]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [435, 446, 449, 455, 456, 457, 463, 466]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [497, 503, 517, 523, 537, 539, 540, 543]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [557, 559, 560, 563, 577, 580, 582, 583]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [597, 603, 634, 665, 671, 685, 691, 705]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [707, 708, 711]
theorem t20 : g20.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20]
#print axioms ok
end SevenProof.SerialCore304
