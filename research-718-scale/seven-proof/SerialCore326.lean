import MaskPilot
namespace SevenProof.SerialCore326
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [550, 570, 581, 590, 592, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000400805c000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000010020170201702e17f000000000000000000010000100201700000000000000000000000000000010000000000000000000000000000000000000000000000000000000000400805c0805c0b85fcb85fcbf9ff80000000040000400805c0805c0b85fc000000000000000000040000400805c000000000000000000000000000000000000000000000000000100201702e17f2e17f2ff7fefe7feffdffc0010020170201702e17f2e17f2fe7fe000000001000010020170201702e17f0000000000000000000000000000000000000000000000000805c0b85fcbfdffbf9ffbfffffff7ffffeffc805c0b85fcb85fcbfdffbf9ffbff7ff000400805c0805c0b85fcb85fcbf9ff8000000000000000000000000000000000000000000000402e17f2fe7fefffffffdfffffffffffff7ff7f6e17f2ff7fefe7fefffffffdfffffbff201702e17f2e17f2ff7fefe7feffdffc00000000000000000000000000000000000000000000170bf9ffbff7fffffffffffffffffdffbffbfffdbf9ffbfffffff7ffffffffffffdffdfdb85fcbfdffbf9ffbfffffff7ffffeffc000000000000000000000000000000000000000000005fcffdfffffffffffff7ffffffeffcfedfffeffeffdffffffffffffffffff7feffeffff6fe7fefffffffdfffffffffffff7fe7f4000000000000000000000000000000000000000000007fefffffdfffffffbff3fbff7fa7f43b7f7ff7ffffffffffffdfffffffbff3fb7fffbffbff7fffffffffffffffffdffbff3fa1d0000000000000000000000000000000000000000000007ff7feffcfeffdfe9fd0e9fd0e81d009ffbfffff7ffffffeffcfeffdfe9fd0edfdffdfffffffffffff7ffffffeffcfe9fd0e8040000000000000000000000000000000000000000000003ff3fa7f43a7f43a0740207402004001ffdffbff3fbff7fa7f43a7f43a074027fefffffdfffffffbff3fbff7fa7f43a074020000000000000000000000000000000000000000000000001fd0e81d0081d0080100001000000000ffcfe9fd0e9fd0e81d0081d008010007ff7feffcfeffdfe9fd0e9fd0e81d00801000000000000000000000000000000000000000000000000000074020040000400000000000000000007f43a074020740200400004000000003ff3fa7f43a7f43a074020740200400000000000000000000000000000000000000000000000000000000010000000000000000000000000000001d008010000100000000000000000001fd0e81d0081d008010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000074020040000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4788 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4788 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [37, 48, 60, 77, 80, 88, 89, 100]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [131, 185, 196, 197, 205, 207, 208, 209]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [210, 211, 212, 213, 214, 215, 216, 217]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [218, 219, 220, 221, 222, 223, 224, 225]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [226, 227, 228, 229, 230, 231, 232, 233]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [234, 235, 236, 237, 238, 239, 240, 241]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [242, 243, 244, 245, 246, 247, 248, 249]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [250, 251, 252, 253, 254, 255, 256, 257]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [258, 259, 260, 261, 262, 263, 264, 265]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [266, 267, 268, 269, 270, 271, 272, 273]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [274, 275, 276, 277, 278, 279, 280, 281]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [282, 283, 284, 286, 287, 288, 289, 290]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [291, 292, 293, 294, 295, 296, 297, 298]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [299, 300, 301, 302, 303, 304, 305, 306]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [307, 308, 309, 310, 311, 312, 313, 314]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [315, 316, 317, 318, 319, 320, 321, 322]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [323, 324, 325, 326, 327, 328, 329, 330]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [331, 332, 333, 334, 335, 336, 337, 338]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [339, 340, 341, 342, 343, 344, 345, 346]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [347, 348, 349, 350, 351, 352, 353, 354]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [355, 356, 357, 358, 359, 360, 361, 362]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [363, 364, 365, 366, 367, 368, 369, 370]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [371, 372, 373, 374, 375, 376, 377, 378]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [379, 380, 381, 382, 383, 384, 385, 396]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [419, 450, 461, 462, 470, 481, 490, 492]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [493, 501, 503, 504, 505, 506, 513, 521]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [533, 618, 629, 630, 638, 641, 658, 670]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [681]
theorem t27 : g27.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27]
#print axioms ok
end SevenProof.SerialCore326
