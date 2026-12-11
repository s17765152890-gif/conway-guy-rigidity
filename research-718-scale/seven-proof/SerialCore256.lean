import MaskPilot
namespace SevenProof.SerialCore256
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 570, 587, 590, 592, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000400000000000000400025400000000000000000000000000000040000000000000000000000000000000000004000000000000000000200000000000000200012a0000000000001000095000000001002095004bd500000000010000000000000010000950000000000000001000000000000001000095000000000000080004a80000000080104a8025ea80000004008254012f540000082544baf5417bf500004000254000000004008254412f540000000004000254000000004000254012f54000000200412a0097aa00000412a25d7aa4bdfa8000209512ebd505efd600412ebdd7fefd457ff502095004bd500000209512ebdd55efd40001000095004bd5001000095104bd525efd4000104a8975ea82f7eb0000975eebff7eb7bffa8104baf75ffbf515ffde8975ffbff7fffd45fef44baf5417bf580004baf75ffbff55ffd400254012f5417bf50254412f75d7bf5bdffd40025d7baffdfa8affef4412ffdffffffef7ff7a25d7feffdffff517fffbaffdffffffffbd17ffdd7fefd457ff7a0097feffdfffffd5fbd004bd505efd457ff54bdd75effff7ff7bffbd004bff7feffffa8bfdfdd75fffffffffdedfffeebff7fffffffff45fff7ffffffffffdffa65ffbff7fffd457efea92f7ffffffffffd57f5417bf515ffd457ef57bfffdffffffef6bf7f5417bffffffff7a2fffbfffdfffffffffd37ffdffbfffffbff7ffd97fffffffff7fffbffe8bdffffffffbd055fdfadefffffff7fffbd5efd457ff515fbd055fd57ffffffffffde92afefd457fffdffbff4cbff7ffffffffffdfff45fffffffffdffaeffff6f7fffffffff5d77f7fa2bfffeffdffa4017bffbdffdfffef5d77a55ffd457ef4157a4017bf57fffff7feffd200bdffd457effd77ffd17bffffffff7febbfffd15ffff7feffd748bdffdefffffff7fe9045effea2bf7febbd7480057ff7b5fbd75de90454815fbd055e9005480057ff55ffbff5deba400035fbd055eba45eff457fffdffbff5d22f7ff515fbff5deba4102bffbdafdffaef5d20001afde82af5d22a41000057ef4957a41152000100157a401520001000057ef5577ae9152080000157a401520815ffd457effd77ae90400d7ef4157ae9152080002bf7a4abd748a90400000abd200a90400800000055e900548000400000000548000400000000055e904548200400000000548000400015fbd055eba454820000055e90054820040000002af4802a41002000000002a4000200000000000015200010000000000000010000000000000001520001000000000000001000000000157a4015208010000000015200010000000000000a9000080000000000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000054800040000000000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4594 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4594 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [12, 23, 37, 40, 41, 43, 83, 100]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [114, 116, 117, 118, 120, 125, 160, 165]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [167, 168, 169, 170, 171, 173, 175, 177]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [185, 192, 194, 197, 202, 231, 248, 253]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [255, 257, 262, 269, 271, 273, 274, 275]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [277, 279, 291, 293, 295, 296, 297, 299]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [301, 308, 313, 315, 316, 317, 318, 319]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [321, 323, 325, 333, 335, 337, 339, 385]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [390, 392, 393, 395, 396, 398, 400, 402]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [410, 417, 419, 421, 422, 423, 425, 427]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [445, 456, 467, 469, 470, 473, 474, 476]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [487, 533, 547, 549, 551, 553, 604, 606]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [610, 627, 630, 635, 675, 677, 681, 683]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [687, 695, 704, 706, 707, 708, 710, 712]
theorem t13 : g13.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13]
#print axioms ok
end SevenProof.SerialCore256
