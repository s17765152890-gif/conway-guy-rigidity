import MaskPilot
namespace SevenProof.SerialCore298
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 550, 570, 581, 587, 592, 594]
def d : Nat := 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000400004008214000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000100000000010000100209500010020950208510e295000000000100000000010000100208500000000000000000000000000000010000000000000000000000000000000004000040082540004008254082544baf5482144bab5438a754faa500004008254000400825408214438a5400000000040000000004000040082140000000000000000000001000010020950209512ebd5208512ebd52eadd7fefd4e2dd5febd53eafd57cb50209512ebd5208512ead50e29d53ea94000100209500010020950208510e29500000000000000004008254082144baf54bab75ffbf538b75ffbf57fbff7fffd4faff5ffbf55fabe5bef54bab75ffbf538b757faf54fabf55f2d4082544baf5482144bab5438a754faa50000000000100208512ead50e2dd7fefd5feffdffff53effdffffd7ffffffffd57effd7fefd5f2df7fefd5feffdffff53ebfd7fefd57eaf96fbd52eadd7fefd4e2dd5febd53eafd57ca1000000008214438b757faf54fbff7ffff5fffffffff55fffffffff5ffffdffbf57fbff7fffd4fbff7ffff5fffffffff55fbff5ffbf57cb7dffbf57fbff7fffd4faff5ffbf55fabe51c2000000410e29d53ebfd7fefd57ffffffffd7ffff7fef95ffff7feff57effdffffd7ffffffffd57ffffffffd7ffff7fefd5feffdffff53effdffffd7ffffffffd57effd7faf95728e1040000008714fabf55fbff5febe57fffdffbfd5fbff7da7d5fbff5ffbf55fffffffff5ffffdffbe57fffdffbfd5fbff7ffff5fffffffff55fffffffff5ffffdffbe55ebfd5da3845082000000010a7d57eaf957aff5768e57effd76ae957bed3eafd57effd7faf95ffff7feff57effdf69f57effd7fefd57ffffffffd7ffff7fef95ffff7feff57effd768e156ae91420801000000000014abe55ca3855aba4508255eba454820569f55fabe55ebfd5da395fbff5daba55efb4fabf55fbff5febe57fffdffbfd5fbff5da395fbff5daba55eba45082054820040000000000000001528e11420815208010001520801000052af95728e156ae91420957ae91520815a7d57eaf957aff5768e57effd76ae957ae91420957ae9152081520801000010000000000000000000000508200400004000000000400000000054a384508205482004000548200400014abe55ca3855aba4508255eba454820548200400054820040000400000000000000000000000000000000100000000000000000000000000000014208010000100000000010000000001528e11420815208010001520801000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000050820040000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4702 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4702 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [1, 3, 41, 43, 63, 74, 81, 83]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [85, 94, 105, 123, 125, 127, 128, 134]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [145, 165, 167, 205, 207, 209, 211, 218]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [229, 231, 240, 242, 248, 249, 251, 253]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [255, 259, 260, 262, 264, 265, 266, 270]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [271, 272, 273, 275, 276, 277, 278, 279]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [281, 282, 283, 284, 286, 287, 288, 289]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [290, 291, 292, 293, 294, 295, 296, 297]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [298, 299, 300, 301, 302, 303, 304, 305]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [306, 308, 309, 310, 311, 315, 316, 317]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [319, 321, 322, 328, 330, 332, 339, 341]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [343, 345, 352, 363, 365, 374, 376, 382]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [383, 385, 387, 405, 416, 425, 427, 429]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [436, 447, 453, 456, 458, 459, 465, 467]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [469, 476, 487, 489, 500, 507, 509, 511]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [513, 551, 553, 573, 584, 591, 595, 613]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [624, 633, 635, 637, 644, 655, 675, 677]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [715, 717]
theorem t17 : g17.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17]
#print axioms ok
end SevenProof.SerialCore298
