import MaskPilot
namespace SevenProof.SerialCore150
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 581, 587, 592, 594]
def d : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000100000000010000100208500000000000000000000000000000010000000000000000000800000000080000001042800000000000000000000000000000080004000000000400004008254000400821408214438a540000000004000000000400004008214000000020000000412a000000410a0400821c52a000000000200000000020001000410a209500010020850209512ead5208512e2d50e29d53ea94000100209500010020850208510ea95000010428100209756a900209716a8510e29f54a000000104a80040010428821608754ebab5482144b8b54bab75ffbf538b756faf54fabf55f294082544bab548214438b5438a75dfaa500825c5aa544baffdfa944bab7d7aa754faaf94a0000825d5aa085821c53ae2d7aefdd7fefd4e2dd7befd5feffdffff5bebfd7fefd57eaf94f2d52eadd5fefd4e29d73ebd53eefff7ea512ebdf7eadd7feffffadd5febff7eabd57ca794a8012eaff5eb8b5e39f75efbf7ffbff7fffd6fbff7ffff7fffffffff5ffbff5ffbf57ca7d4fbf57faffdfffd4fbbf7dfbf75ffbfffeb75ffbffffbff7ffffffaff5ffbffdfaae53ca7d528257feffd7bebdfbeffdffffdfffffffffdffffffffffffffff7fefdffeffd7fff53eafd57ffd7fefff7ffdd7feffffeffdffffffeffdffffffffffffffff7effd7fefff7a8a53eabe528af7ffbff5ffbf7fffffffffffffffdffbffffffdffbffffbff5dfff7ffbff5fff55fabe57fff5ffbffdfbff7fffffffffffffffdfffffffffdffffdffbefdebef5ffbff520a55f29e53aafdffeffd7fafffffff7feffffeffd76bfffeffd77efdf7eef95fffdffaff57ef95f29f57effd7feffd7fffffffff7ffff7fefb5ffff7fefff7efbd77ce3d68ebd7faba400a94f29f55eabf7febfd5daffffbff5dabf7deba452bf7ffbbe55ebe75ca395fbfd5daba55a794fabf55fbff5febed7fffdffbfd5fbef5da395fbff5dfbaf5a3ae51c20d082ad5d208000294faaf9572af5f6ae914afdffae9152ad1d208052afdd728e1568e11420956ae91520814a7d57eaf957afb5768e57effd76ae9568e91420956aeb9570834208a104001000a9040000002957ca38450ab47482004ab574820040a104000054ab84508205082004000548200400014abe55ca3855a3a4508255aba4548205082004000548228410004000200000000020000000002a51c20801028410000002a4100000002000000014208010000100000000010000000001528e1142081420801000152080100001000000000100008000000000000000000000000000000a104000000080000000008000000000000000000400000000000000000000000000000050820040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4417 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4417 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [1, 3, 9, 10, 12, 14, 15, 17]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [19, 20, 21, 23, 25, 30, 43, 54]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [56, 67, 74, 140, 151, 180, 191, 211]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [222, 224, 228, 242, 255, 266, 268, 282]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [284, 286, 288, 295, 297, 299, 305, 306]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [308, 310, 326, 328, 339, 352, 359, 370]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [436, 476, 496, 507, 513, 520, 525, 527]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [533, 538, 540, 551, 562, 564, 566, 567]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [569, 571, 572, 573, 575, 577, 578, 580]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [582, 584, 591, 595, 596, 601, 602, 604]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [606, 607, 611, 613, 615, 617, 624, 637]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [648, 650, 659, 661, 690, 701]
theorem t11 : g11.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11]
#print axioms ok
end SevenProof.SerialCore150
