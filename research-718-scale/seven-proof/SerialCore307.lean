import MaskPilot
namespace SevenProof.SerialCore307
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 550, 570, 587, 592, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000040000400021c000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000100000000010000100009700010000970008700439f0000000001000000000100001000087000000000000000000000000000000100000000000000000000000000000000040000400025c000400025c0025c012ffc021c012ffc10e7c073ef8000400025c000400025c0021c010e7c000000000400000000040000400021c00000000000000000000010000100009700097004bff0087004bff04bff05fffe439f05ffff1cfbe07df7c0097004bff0087004bff0439f01cfbe000100009700010000970008700439f0000000000000000400025c0021c012ffc12ffc17fff90e7c17fff97fff97ffff73efc7ffffdf7df03effc12ffc17fff90e7c17fffc73ef81f7df0025c012ffc021c012ffc10e7c073ef80000000001000087004bff0439f05fffe5fffe5ffffdcfbe5ffffdffffdfffff7dfff7ffffefbff05fffe5fffe5ffffdcfbf1fffff7df7c0fbff04bff05fffe439f05fffe1cfbe07df7c0000000021c010e7c17fff873ef97ffff7ffff7ffffdf7df7ffffdffffdfffffbffffbfffff7fef97ffff7ffff7ffffdf7ffdfffffbeffc17fff97fff97ffff73ef87ffff1f7df03ef9c0000000439f01cfbe1ffffc7df7dfffff7ffff7ffff4fbff7ffffeffffefffffdffffdfffff7df7dfffff7ffff7ffffeffffefffffdffbe5ffffdffffdfffff7df7c7ffff0fbe701f384000000073ef81f7df1ffffc3ef9dffffd3fffd3fffd07fefbfffff7ffdf7ffffdffffdffffd3effdfffffbffffbfffff7ffff7ffffdf7df7ffffdffffdffffd3ef9c3fffd07ce100708000000007df7c0fbe70ffff41f384ffff41ffa41ffbe07df7dfffff1fbe77ffff4ffff4ffff41ffbefffffdfff7dfffff7ffff7ffff4fbe77ffff4ffff4ffff41f3841ffa401c2000100000000003ef9c07ce107fe90070807fe90074801f7df03ef9c7fffd07ce13fffd07fe907fef81f7df7ffffc7ef9dffffd3fffd3fffd07ce13fffd07fe907fe9007080074800040000000000000001f38401c2001d200010001d200010000fbe701f3841ffa401c201ffa401d2007df7c0fbe71ffff41f384ffff41ffa41ffa401c201ffa401d2001d2000100001000000000000000000000070800040000400000000040000000007ce10070800748000400074800040003ef9c07ce107fe90070807fe9007480074800040007480004000040000000000000000000000000000000010000000000000000000000000000001c200010000100000000010000000001f38401c2001d200010001d20001000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000070800040000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4714 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4714 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [3, 9, 31, 51, 74, 94, 117, 128]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [134, 135, 137, 157, 177, 199, 205, 211]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [217, 218, 219, 239, 240, 241, 242, 248]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [254, 255, 259, 260, 261, 262, 263, 264]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [265, 271, 272, 276, 277, 278, 279, 281]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [282, 283, 284, 286, 287, 288, 289, 290]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [291, 292, 293, 294, 295, 296, 297, 298]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [299, 300, 301, 302, 303, 304, 305, 306]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [307, 308, 309, 310, 311, 315, 316, 322]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [328, 329, 330, 331, 332, 333, 339, 345]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [351, 352, 353, 373, 374, 375, 376, 382]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [388, 389, 393, 413, 415, 416, 435, 436]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [453, 455, 456, 457, 458, 459, 470, 476]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [499, 513, 519, 541, 561, 583, 584, 601]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [624, 644, 667, 687, 709, 715]
theorem t14 : g14.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14]
#print axioms ok
end SevenProof.SerialCore307
