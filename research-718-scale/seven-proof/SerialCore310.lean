import MaskPilot
namespace SevenProof.SerialCore310
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 550, 581, 587, 590, 592, 594]
def d : Nat := 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000400000008254000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000100000000010000000209500000020950000412ebd5000000000100000000010000000209500000000000000000000000000000010000000000000000000000000000000004000000082540000008254000104baf5400104baf5400975ffbf5000000082540000008254000104baf5400000000040000000004000000082540000000000000000000001000000020950000412ebd5000412ebd50025d7fffd4025d7fefd512ffdffff50000412ebd5000412ebd50025d7fefd4000000209500000020950000412ebd500000000000000000008254000104baf5400975ffff500975ffbf504bffffffd44bff7ffff55efffffef5400975ffff500975ffbf544bff7fffd4000104baf5400104baf5400975ffbf50000000000000000412ebd50025d7fefd412fffffff512ffdffff517fffffffd57bfffffffd5ffff7fefd412fffffff512ffdffffd57bfffffbd50025d7fffd4025d7fefd412ffdffff5000000000000000975ffbf504bff7fffd45ffffffff45efffffef55fffffffff57ffffffffd5fbff7fffd45ffffffff55effffffff57fffdffbf504bffffffd44bff7fffd45efffffef4000000000000012ffdffff517bfffffbd17fffffffd15ffff7fefd5fffffffff57ffffffffd57bfffffbd57ffffffffd5fffffffff57effdffff517fffffffd17bfffffbd15ffff7fe9000000000000005efffffef457fffdffa457ffffffa415fbff7fffd5fffffffef55ffffffff457fffdffbf57ffffffffd5fffffffff55efffffef45ffffffff457fffdffa415fbff5d20000000000000015ffff7fe9057effd748057fffd7480157bfffffbd57ffff7fe915ffffffe9057effdffff57fffffffbd57fffffffd15ffff7fe915ffffffe9057effd7480157ae90400000000000000015fbff5d20055eba4100055eba41000057fffdffa455fbff5d2015ffff5d20055efffffef55ffffdffa457ffffffa415fbff5d2015ffff5d20055eba4100005482000000000000000000157ae90400015208000001520800000057effd7480157ae90400157ae90400015ffff7fe9157effd748057fffd7480157ae90400157ae9040001520800000010000000000000000000000548200000004000000000400000000055eba4100005482000000548200000015fbff5d20055eba4100055eba41000054820000005482000000040000000000000000000000000000000010000000000000000000000000000001520800000010000000001000000000157ae90400015208000001520800000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000054820000000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4722 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4722 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [12, 17, 19, 21, 23, 61, 63, 65]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [103, 105, 107, 114, 125, 143, 145, 147]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [148, 149, 151, 185, 187, 188, 189, 191]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [196, 220, 225, 227, 228, 229, 231, 233]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [251, 262, 264, 265, 267, 268, 269, 270]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [271, 272, 273, 274, 275, 276, 277, 278]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [279, 280, 281, 282, 283, 284, 286, 287]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [288, 289, 290, 291, 292, 293, 294, 295]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [296, 297, 298, 299, 300, 301, 302, 303]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [304, 305, 306, 307, 308, 309, 310, 311]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [312, 313, 314, 315, 316, 317, 318, 319]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [320, 321, 322, 323, 325, 330, 354, 359]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [361, 362, 363, 365, 367, 385, 396, 398]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [399, 401, 402, 403, 405, 407, 436, 438]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [439, 441, 442, 443, 444, 445, 447, 449]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [456, 467, 485, 487, 489, 522, 527, 529]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [531, 533, 567, 569, 571, 573, 575, 604]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [611, 613, 615, 653, 655, 657, 695, 697]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [699, 701, 706]
theorem t18 : g18.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18]
#print axioms ok
end SevenProof.SerialCore310
