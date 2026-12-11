import MaskPilot
namespace SevenProof.SerialCore140
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 570, 587, 592, 594]
def d : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000040000000004000040002140000000000000000000000000000004000000000000000000200000000020000200010a000000000000000000000000000000200010000000001000010000950001000095000850042950000000001000000000100001000085000000008000080004a800080004a8104280214a800000000080000000008000480004280254000400025400254012f540254092b5410a54052a500004000254000400025400214012a540200012a0412a0097aa410a0495aa1c52a029528000200012a001200012a0095a00952a4bd50095024bd504bd525efd64ad50f6bd514a94054b500095004bd50095004ad504a9525ea94428125ea9756a92f7eb714a87b5ea9f54a02a5a8004a8025ea825680256a92f5e92f54b7bf592f54bfbf597bf5bdffd7daf54ffaf5552d4016f5412f5417bf512b5497af5d5aa5bdfadc52a5fdfaffd7adeffeb7d52a7fd7aaf94a00b7aa095aa0bdfacad7a4bd7afefd6defd6f7ff7fefd7ffff5f7ff5bffbd7febd57defd45bd505efd45efd657ff756bd7f7ebff5eb7bffbdf54bffffefff5adffdebfe56abef7ea394a82f7ea2b5eb2bffbdaf5bfbf5ffffd7dffdeffef7ffff7ffef5ffef5ff7bf5f7bf51dffd57bf515ffdd5ffded7ef7d7afffffbffd6f7ff7bff97bfff7ffff5affbdfaded7a8effea29528affee2bd6f6bf7bfeb5ffffdfffbd3ffbdffded7ffbffffebd7defd6f7ff577ff515fbd57ff715fbdf5fbdff5efff5efffdffffdeffef7ff7d7ffff5fbfb5eb7bffa9af5a8afde82a538afdefaad4ffaf7ff6b5ffefffffa55f7bffbdaf5ffafdfd7ad5dffd4d7ef457ef4157b457ef7d57affd7bffb5ffdf5ffffd7effdffded7ef6d7efebd7a4bd6a6bf7a0ab520abda00a53eabd7fca957daffef6bd7febf7f4a9476bf7b4ab575ebd255a915fbd055e9055ed00569555ebfe55eb7d7ff7b5fbd35fbfa55e935fbda55e92f5e92ad4802d482af4802a4002b4a80a55f2af5bc2a51dafde92ad5d2af49028452af4952a4156a401520157a401520015a54052a5157ade156a4d7ef4957a4157a481520157a4a95200b5200a900009000a900008000295280a9470ab5240a104abd200a9040a900008054a900508005480004000548000400014a94054a1055a920548055e900548005480004000548028400024000200000000020000000002a5080284102a400020002a400020000200000001420001000010000000001000000000152840142001520001000152000100001000000000100008000000000000000000000000000000a100008000080000000008000000000000000000400000000000000000000000000000050800040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4406 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4406 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [1, 3, 4, 6, 8, 9, 10, 12]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [14, 26, 30, 31, 32, 34, 36, 41]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [43, 46, 51, 54, 56, 63, 68, 78]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [80, 83, 85, 105, 120, 125, 127, 128]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [140, 145, 157, 162, 165, 167, 180, 202]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [204, 209, 211, 217, 222, 229, 231, 234]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [239, 251, 253, 255, 259, 271, 273, 275]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [276, 277, 279, 281, 288, 293, 295, 297]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [299, 311, 315, 316, 317, 319, 321, 328]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [333, 339, 341, 348, 353, 363, 365, 370]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [383, 385, 390, 405, 425, 430, 442, 447]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [459, 465, 467, 487, 489, 496, 504, 507]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [509, 514, 516, 519, 524, 536, 538, 540]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [541, 544, 546, 551, 553, 556, 558, 560]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [561, 562, 564, 566, 573, 578, 580, 582]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [583, 584, 586, 588, 591, 595, 596, 600]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [601, 602, 604, 606, 613, 618, 624, 626]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [628, 630, 633, 635, 637, 638, 648, 650]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [655, 667, 670, 672, 675, 677, 690, 712]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [714, 715, 717]
theorem t19 : g19.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19]
#print axioms ok
end SevenProof.SerialCore140
