import MaskPilot
namespace SevenProof.SerialCore172
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 570, 587, 590, 592, 594]
def d : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000040000000000000040002540000000000000000000000000000004000000000000000000200000000000000200012a00000000000000000000000000000020001000000000000001000095000000001000095004bd50000000001000000000000001000095000000000000080004a80000000080104a8025ea800000000080000000000000080004a80254000000004000254012f54004008254412f5417bf500004000254000000004000254012f54000000200412a0097aa00000412a25d7aa0bdfa8000200012a00000000200012a0097aa4bd5001002095004bd505efd609512ebdd55efd457ff500095004bd5001000095104bd525efd4000104a8975ea82f7eb0000975eebff7ea2bffa8004a8025ea80000004a8825ea92f7eb7bf582544baf5417bf595ffdfaf75ffbff55ffd457ef4012f5417bf50254412f75d7bf5bdffd40025d7baffdfacaffef4012ffdffbfffea2bf7a0097aa0bdfa80002097baebdfadeffef7ff7ebdd7fefd457ff7b5fbffeffdfffffd5fbd055fd505efd457ff54bdd75effff7ff7bffbd004bff7feffffbdafdfd525effffffffde82afea82f7ea2bffa8004baf7fffbffbdffded7efffbff7fffd457efebd7f7ffffffffffd57f5417bf515ffd457ef57bfffdffffffef6bf7f5417bffffffff7f5ebfbf5bdffffffeffd200bdfa8affea2bf7a0097fefffffff7b5fbfaf5fdffffffffbd055fdfadefffffff7fffbd5efd457ff515fbd055fd57ffffffffffdfd7afefd457fffdffbffefd6f7ff7bffbfffdeba4002bffa8afde82afea82f7fffffffef4957f7eb7bfffeffdffa4017bffbdffdfffef5d77a55ffd457ef4157f5417bf57fffff7fefffbf5bdffd457effd77afdffdeffef6bf7aebbd2080002bf7a0abd200bdfa8affffbff7fe9005effea6bf7febbd7480057ff7b5fbd75de90454815fbd055e9005efd457ff55ffbff5debf7ff535fbd055eba454835fbdafde92af4822a40000002af4802a4002bffa8afdffaef5d20001afde82af5d22a41000057ef4957a41152000100157a401520015ffd457ef5577ae91520d7ef4157a40152080100157a4abd200a90000800000000a9000080002bf7a0abd748a90400000abd200a90400800000055e900548000400000000548000400015fbd055e90454820040055e90054800040000000054802a400020000000000000020000000002af4802a41002000000002a400020000000000001520001000000000000001000000000157a40152000100000000152000100000000000000100008000000000000000000000000000000a900008000000000000008000000000000000000400000000000000000000000000000054800040000000000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4446 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4446 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [6, 8, 10, 11, 12, 14, 16, 23]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [28, 30, 31, 32, 33, 34, 35, 36]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [37, 38, 40, 41, 43, 54, 83, 88]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [91, 93, 100, 108, 110, 115, 117, 125]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [160, 165, 167, 168, 169, 170, 171, 173]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [175, 177, 185, 192, 194, 197, 202, 231]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [248, 253, 255, 257, 262, 269, 271, 273]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [274, 275, 277, 279, 291, 293, 295, 296]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [297, 299, 301, 308, 313, 315, 316, 317]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [318, 319, 321, 323, 325, 333, 335, 337]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [339, 385, 393, 395, 400, 402, 410, 417]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [419, 421, 422, 423, 425, 427, 445, 456]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [470, 477, 479, 482, 487, 499, 504, 516]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [533, 538, 540, 544, 546, 547, 549, 551]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [552, 553, 554, 555, 556, 557, 558, 559]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [560, 562, 564, 576, 578, 580, 582, 584]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [586, 598, 600, 601, 602, 603, 604, 606]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [608, 610, 618, 620, 622, 624, 625, 626]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [627, 628, 630, 635, 670, 675, 677, 678]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [680, 681, 683, 685, 687, 695, 702, 704]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [707, 712]
theorem t20 : g20.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20]
#print axioms ok
end SevenProof.SerialCore172
