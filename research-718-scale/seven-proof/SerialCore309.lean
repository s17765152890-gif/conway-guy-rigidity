import MaskPilot
namespace SevenProof.SerialCore309
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 550, 581, 587, 590, 592, 593]
def d : Nat := 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000100000002096000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000040000000004000000082580000008258000104b2df0000000000400000000040000000825800000000000000000000000000000040000000000000000000000000000000010000000209600000020960000412cb7c000412cb7d002596fbff0000000209600000020960000412cb7c00000000010000000001000000020960000000000000000000000400000008258000104b2df000104b2df000965beffc00965beffd84b7dffffd8000104b2df000104b2df400965beffc000000082580000008258000104b2df000000000000000000020960000412cb7c002596fbff002596fbff012df7ffff612df7ffff7d6ffffffb7c002596fbff002596fbff612df7ffff60000412cb7c000412cb7c002596fbff0000000000000000104b2df000965beffc04b7dffffd04b7dffffd85bffffffdf5bfffffeffdffffdfeffc04b7dffffd84b7dffffdf5bfffffedf000965beffc00965beffc04b7dffffd0000000000000002596fbff012df7ffff416fffffff416ffffffb7d7ffffffbff7ffff7ffff7feff7ffff616fffffff7d6ffffffbff7ffff7fbff012df7ffff412df7ffff416ffffffb4000000000000004b7dffffd05bfffffed05ffffffed05ffffdfeffdffffdffffdffbffffffd7dbfffffedf5ffffffeffdffffdffffdffbfdffffd05bffffffd05bfffffed05ffffdf690000000000000016ffffffb417ffff7da417ffff7da407feff7ffff7feffffffb5f7ffffffb437ffff7fbff7ffff7ffff7fefffffff5f6ffffffb417ffffffb417ffff7da407fefb4d20000000000000005ffffdf6901ffbed34801ffbed348007dbfffffed7dffffdf690dffffdf6901ffbfdffffdffbfffffed7dffffffed0dffffdf6905ffffdf6901ffbed348007da690400000000000000007fefb4d2001f69a410001f69a41000037ffff7da437fefb4d2007fefb4d2001f6ffffffb5f7ffff7da437ffff7da407fefb4d2007fefb4d2001f69a410000348200000000000000000007da69040000d208000000d2080000001ffbed348017da69040007da69040000dffffdf690dffbed34801ffbed348007da69040007da69040000d2080000001000000000000000000000034820000000400000000040000000001f69a4100003482000000348200000007fefb4d2005f69a410001f69a41000034820000003482000000040000000000000000000000000000000010000000000000000000000000000000d2080000001000000000100000000007da69040000d208000000d20800000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000034820000000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4721 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4721 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [13, 16, 22, 24, 53, 64, 84, 104]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [115, 124, 144, 146, 147, 148, 149, 150]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [152, 155, 184, 186, 187, 188, 189, 190]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [192, 195, 221, 224, 226, 227, 228, 229]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [230, 232, 252, 258, 261, 263, 264, 266]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [267, 268, 269, 270, 271, 272, 273, 274]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [275, 276, 277, 278, 279, 280, 281, 282]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [283, 284, 286, 287, 288, 289, 290, 291]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [292, 293, 294, 295, 296, 297, 298, 299]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [300, 301, 302, 303, 304, 305, 306, 307]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [308, 309, 310, 311, 312, 313, 314, 315]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [316, 317, 318, 319, 320, 321, 322, 323]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [324, 326, 329, 355, 358, 360, 361, 362]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [363, 364, 366, 386, 392, 395, 397, 398]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [400, 401, 402, 403, 404, 406, 426, 432]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [435, 437, 438, 440, 441, 442, 443, 444]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [445, 446, 457, 466, 486, 497, 523, 526]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [528, 534, 563, 566, 568, 569, 571, 574]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [603, 614, 634, 654, 665, 694, 696, 702]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [705]
theorem t19 : g19.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19]
#print axioms ok
end SevenProof.SerialCore309
