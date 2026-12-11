import MaskPilot
namespace SevenProof.SerialCore319
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 570, 581, 590, 592, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000400805c000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000100000000000000100201700000000100201702e17f0000000001000000000000001002017000000000000000000000000000000100000000000000000000000000000000000000400805c00000000400805c0b85fc00000805c4b85fcbf9ff8000400805c00000000400805c0b85fc000000000400000000000000400805c0000000000000000000000000000000100201702e17f00000201702e17f2fe7fe00412e37f7fe7feffdffc201702e17f00000201712e17f2fe7fe000100201700000000100201702e17f00000000000000000000000000000805c0b85fcbf9ff80100b85fcbf9ffbff7ff0975ffbfffff7ffffeffcb85fcbf9ff80104b8dfdff9ffbff7ff0805c0b85fc00000805c0b85fcbf9ff80000000000000000000000000402e17f2fe7feffdffc05c2fe7feffdfffffbff2ffffffffffffff7ff7f6fe7feffdffc25d7fefffffdfffffbff2e17f2fe7fe00402e17f2fe7feffdffc000000000000000000000000170bf9ffbff7ffffeffc17f3ff7fffffffdffdfdbfffffffffffbffbfbffbff7ffffeffcbfffffffffffffdffdfdbf9ffbff7ff0170bf9ffbff7ffffeffc0000000000000000000000005fcffdffffffff7fe7f41ffbfffff7feffefeffefffffffffffedfdffdffffffff7ff7f6fffffffffffeffefeffeffdfffffbff05fcffdffffffff7fe7f40000000000000000000000007fefffffdffbff3fa1d01ffdffbff3fb7f7ff7fffffffffffffa7fefffffdffbffbfbffbfffffffffffb7f7ff7fffffffdff9fd07fefffffdffbff3fa1d00000000000000000000000007ff7feffcfe9fd0e80400ffcfe9fd0e9ffbfffff7ffffeffd7487ff7feffcfedfdffdfffffffffffffe9ffbfffff7feffcfe87407ff7feffcfe9fd0e80400000000000000000000000003ff3fa7f43a07402000007f43a074021ffdffbff3ff7f63a41003ff3fa7f43a7fefffffdfffffbff5d21ffdffbff3fa7f43a01003ff3fa7f43a0740200000000000000000000000000001fd0e81d00801000000001d008010000ffcfe9fd0e91d00800001fd0e81d0087ff7feffcffdfd8e90400ffcfe9fd0e81d00800001fd0e81d008010000000000000000000000000000000074020040000000000000040000000007f43a074020040000000074020040003ff3fa7f43a47402000007f43a07402004000000007402004000000000000000000000000000000000000010000000000000000000000000000001d008010000000000000010000000001fd0e81d00801000000001d00801000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000074020040000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4748 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4748 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [17, 29, 37, 40, 88, 100, 108, 120]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [131, 154, 165, 166, 167, 168, 169, 171]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [179, 180, 191, 225, 236, 237, 245, 247]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [248, 249, 250, 251, 252, 253, 254, 255]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [256, 257, 258, 259, 260, 261, 262, 263]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [264, 265, 266, 267, 268, 269, 270, 271]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [272, 273, 274, 275, 276, 277, 278, 279]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [280, 281, 282, 283, 284, 286, 287, 288]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [289, 290, 291, 292, 293, 294, 295, 296]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [297, 298, 299, 300, 301, 302, 303, 304]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [305, 306, 307, 308, 309, 310, 311, 312]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [313, 314, 315, 316, 317, 318, 319, 320]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [321, 322, 323, 324, 325, 326, 327, 328]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [329, 330, 331, 332, 333, 334, 335, 336]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [337, 338, 339, 340, 341, 342, 343, 344]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [345, 356, 379, 390, 401, 402, 410, 412]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [413, 414, 415, 419, 421, 422, 423, 424]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [425, 426, 427, 439, 450, 461, 462, 470]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [473, 481, 493, 552, 553, 564, 598, 610]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [618, 630, 678, 681, 689, 701]
theorem t19 : g19.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19]
#print axioms ok
end SevenProof.SerialCore319
