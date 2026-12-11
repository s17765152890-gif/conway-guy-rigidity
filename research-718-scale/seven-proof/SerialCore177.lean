import MaskPilot
namespace SevenProof.SerialCore177
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 581, 587, 590, 592, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000010000000000000010020950000000000000000000000000000001000000000000000000080000000000000000104a8000000000000000000000000000000800040000000000000040082540000000000082544baf540000000004000000000000004008254000000000000000412a00000000000400825d7aa000000000200000000000000000412a209500000000000209512ebd500000200412ebdd7fefd4000100209500000000000209512ebd500000000010020975ea80000100209512ebff7ea000000104a8000000000000020975eebaf540000080104baf75ffbf500104a8975ffbff7fffd4082544baf540000000104baf75ffbf5000040082544baffdfa80082544baf75ffbfffea0000825d7aa0000000002004baffdfffefd400412a25d7feffdffff5825d7baffdffffffffbd12ebdd7fefd400010025d7fefffffff50209512ebdd7feffffac12ebdd7feffdfffffde80012ebff7ea000000104a897ffffffffffd60975eebff7fffffffef6ebff7ffffffffffdffb75ffbff7fffd4082544bff7fffffffef44baf75ffbff7fffff7b75ffbffffffffffeffd20025ffbfffea0000825d7bafffffffffffbdbaffdffbffffffff7fedfffffffffff7feffd76ffdffffffffbd12ebdd7fffffffffffedd7feffdffffffffbff6ffdffffffffbff7feba4000bdfffffde80012ebff7feffffffffdffb7feffffffffdffbff5dbffffffffffff5deba45effffffffdffb75ffbff7ffffffffffdbff7fffffffeffdffaedefffffffffffaef5d2080002bfffeffd20025ffbffffffffffeffd76f7fffff7feffd77ae917bffffffff7fe91520815ffff7feffd76ffdfffffffffff7febb7bffffffff7febbd74835fffffffffff48a9040000002bf7feba4000bdfffffdffbff5deba41affffbff5deba45482057ffffffbff5d200400015fbff5deba45effffffffdffaef5d20d7fffdffbff5d22a410015fbfffdffae90020000000002af5d2080002bfffeffd77ae91520800afdffae91520801000057effd77ae9040000000157ae91520815ffff7feffd748a9040057effd77ae9040080000157aebbd748200000000000000a9040000002bf7feba4548200400000abd748200400000000055eba4548200000000000548200400015fbff5deba410020000055eba454820000000000054822a410000000000000000020000000002af5d20801000000000002a410000000000000001520801000000000000001000000000157ae9152080000000000152080100000000000000100008000000000000000000000000000000a904000000000000000008000000000000000000400000000000000000000000000000054820040000000000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4457 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4457 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [12, 17, 19, 20, 21, 22, 23, 24]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [25, 26, 27, 28, 29, 30, 31, 32]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [34, 35, 37, 41, 43, 54, 65, 100]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [111, 114, 125, 160, 171, 182, 184, 188]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [191, 242, 244, 248, 253, 255, 259, 261]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [262, 264, 265, 266, 268, 273, 308, 319]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [322, 326, 328, 339, 350, 396, 399, 410]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [445, 456, 467, 469, 473, 476, 481, 527]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [529, 533, 538, 540, 544, 546, 547, 549]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [551, 552, 553, 555, 556, 557, 558, 559]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [560, 561, 562, 563, 564, 565, 566, 567]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [568, 569, 571, 573, 575, 604, 606, 607]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [609, 610, 611, 612, 613, 614, 615, 616]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [617, 618, 619, 621, 622, 624, 635, 681]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [692, 694, 698, 701, 706]
theorem t14 : g14.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14]
#print axioms ok
end SevenProof.SerialCore177
