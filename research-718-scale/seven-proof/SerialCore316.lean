import MaskPilot
namespace SevenProof.SerialCore316
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 570, 581, 587, 590, 592, 594]
def d : Nat := 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000004008254000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000100000000000000100209500000000100209512ebd5000000000100000000000000100209500000000000000000000000000000010000000000000000000000000000000000000040082540000000040082544baf540000082544baf75ffbf5000040082540000000040082544baf5400000000040000000000000040082540000000000000000000000000000000100209512ebd500000209512ebdd7fefd400412ebdd7feffdffff50209512ebd500000209512ebdd7fefd4000100209500000000100209512ebd50000000000000000000000000000082544baf75ffbf500104baf75ffbff7fffd40975ffbff7fffffffef44baf75ffbf500104baf75ffbff7fffd4082544baf540000082544baf75ffbf500000000000000000000000000412ebdd7feffdffff5025d7feffdffffffffbd12ffdfffffffffff7ffdd7feffdffff5025d7feffdffffffffbd12ebdd7fefd400412ebdd7feffdffff50000000000000000000000000975ffbff7fffffffef44bff7ffffffffffdfff75fffffffffdffbffffbff7fffffffef44bff7ffffffffffdfff75ffbff7fffd40975ffbff7fffffffef40000000000000000000000012ffdfffffffffff7fe917bffffffff7feffffeffdfffffffffd77ffdfffffffffff7ffdd7fffffffff7feffffeffdffffffffbd12ffdfffffffffff7fe90000000000000000000000005effffffffdffbff5d2057fffdffbff5dfff7ffffffffffdffa45effffffffdffbffffbff7fffffffff5dfff7ffffffffffdffa45effffffffdffbff5d200000000000000000000000015ffff7feffd77ae9040057effd77ae917bffffffff7feffd74815ffff7feffd77ffdfffffffffff7fe917bffffffff7feffd74815ffff7feffd77ae904000000000000000000000000015fbff5deba454820000055eba45482057fffdffbff5deba410015fbff5deba45effffffffdffbff5d2057fffdffbff5deba410015fbff5deba454820000000000000000000000000000157ae91520801000000001520801000057effd77ae9152080000157ae91520815ffff7feffd77ae9040057effd77ae9152080000157ae9152080100000000000000000000000000000000548200400000000000000400000000055eba4548200400000000548200400015fbff5deba454820000055eba45482004000000005482004000000000000000000000000000000000000010000000000000000000000000000001520801000000000000001000000000157ae91520801000000001520801000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000054820040000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4742 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4742 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [23, 37, 41, 43, 83, 94, 114, 125]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [160, 165, 167, 168, 169, 171, 172, 174]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [185, 231, 242, 244, 245, 247, 248, 249]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [250, 251, 252, 253, 254, 255, 256, 257]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [258, 259, 260, 261, 262, 263, 264, 265]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [266, 267, 268, 269, 270, 271, 272, 273]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [274, 275, 276, 277, 278, 279, 280, 281]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [282, 283, 284, 286, 287, 288, 289, 290]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [291, 292, 293, 294, 295, 296, 297, 298]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [299, 300, 301, 302, 303, 304, 305, 306]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [307, 308, 309, 310, 311, 312, 313, 314]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [315, 316, 317, 318, 319, 320, 321, 322]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [323, 324, 325, 326, 327, 328, 329, 330]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [331, 332, 333, 334, 335, 336, 337, 338]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [339, 340, 341, 342, 343, 345, 350, 385]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [396, 407, 409, 413, 415, 416, 418, 419]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [420, 421, 422, 423, 425, 427, 445, 456]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [467, 469, 473, 487, 533, 544, 546, 547]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [549, 551, 553, 558, 604, 624, 635, 675]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [677, 681, 695]
theorem t19 : g19.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19]
#print axioms ok
end SevenProof.SerialCore316
