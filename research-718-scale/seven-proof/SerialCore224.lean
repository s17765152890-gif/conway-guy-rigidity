import MaskPilot
namespace SevenProof.SerialCore224
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 550, 570, 587, 592, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000400000000040000400021400000000000000000000000000000040000000000000000000000000000000000004000000000000000000200000000020000200010a000000010000100009500010000950208500429500000000010000000001000010000850000000000000001000000000100001000085000000008000080004a800080004a8104280254a80400025408254012f548214092b5438a54052a500004000254000400025408214410a540000400004000254000400025400214012a540200012a0412a0097aa410a0495aa1d52a4bd52885024bd52ead525efd6e2d50f6bd53ea94054b502095004bd52085124ad50e29d514a940009500095004bd50095004ad504a9525ea94428125ea9756a92f7eb714a97f5ebbf54b7bf5b8b54bfbf5ffbf53dffd6faf54ffaf55f294096f54bab5497bf5b8a757daf54fbaf5552d4012f5412f5417bf512b5497af5d5aa5bdfadc52a5fdfaffd7adeffef7d52fffd7fefd4f7ff7befd5ffffdffff53fffd7fefd57defd6f2952fefd7febd5f7ff5beebd7febd57defd45bd505efd45efd657ff756bd7f7ebff5ea7bffbdf54affffffff5bdffdefff57ffff7fffd4ffff7ffff5fffffffff55ffff5ffbf53dffdefaa57ffff7ffaf5ffef5ff7bf5f7bf51dffd57bf515ffdd5ffded7ef7d7afffffbffd6a7ff7bff95efff7ffff53fffdffffd7ffffffffd57ffffffffd7ffff7fff95ffffdffef53ffbdffcad7ffbffffebd7defd6f7ff577ff515fbd57ff715fbdf5fbdff5efff5ebffdffffd4abef7ff795fbff5ffff55fffffffff5ffffdfffe57fffdffffd5ffef7ff7b5fffffffea55f7bffbcaf5ffafdfd7ad5dffd4d7ef457ef4157b457ef7d57affd7aefb5ffdf57affd7efe9529ed7ef7d57effd7fff95ffff7ffff57efbdffde57effd7ffe957deffef6bd7febf7f4a9476bf7b4ab575ebd255a915fbd055e9055e900569555ebbe55eb7d5ca3b5fbd255aba55ed20529f55ebfe55ebed7ff795fbff5fbfa55a3b5fbda55fbaf5fd2a51dafde92ad5d2af49028452af4952a4156a401520157a401520015200052a515728e156a491420957a401520815a54052af957ade1568ed7ef4956ae957a481422957a4a9570ab5240a104abd200a9040a900008054a900508005480004000548000400004000054a104508205480004000548000400014a94054a3855a920508255e90054820548000402a5480284102a400020002a400020000200000001420001000010000000001000000000000000142000100001000000000100000000015284014208152000100015200010000100000000a1000080000800000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000050800040000400000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4554 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4554 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [1, 3, 41, 43, 63, 80, 81, 83]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [85, 105, 118, 123, 125, 127, 128, 140]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [145, 157, 158, 160, 162, 165, 167, 180]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [202, 204, 209, 211, 217, 222, 229, 231]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [234, 239, 251, 253, 255, 259, 271, 273]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [275, 276, 277, 279, 281, 288, 293, 295]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [297, 299, 311, 315, 316, 317, 319, 321]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [328, 333, 339, 341, 348, 353, 363, 365]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [370, 383, 385, 390, 392, 405, 425, 427]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [429, 430, 432, 434, 436, 442, 447, 459]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [464, 465, 467, 469, 476, 487, 489, 507]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [509, 511, 513, 551, 553, 573, 591, 595]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [613, 633, 635, 637, 650, 655, 667, 672]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [675, 677, 710, 712, 714, 715, 717]
theorem t13 : g13.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13]
#print axioms ok
end SevenProof.SerialCore224
