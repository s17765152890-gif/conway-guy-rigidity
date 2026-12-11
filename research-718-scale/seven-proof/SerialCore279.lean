import MaskPilot
namespace SevenProof.SerialCore279
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 550, 570, 587, 592, 593, 594]
def d : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000010000100008700000000000000000000000000000010000000000000000000000000000000000001000000000000000000000000000008000080004380000000000000000040000400025c0821c010e7c000000000000000000040000400021c000000000000000000000000040000400021c0000000000000000020000200012e0410e00873e00000000000100009702087024bff0e39f01cfbe000000001000010000970208700439f000000000000001000010000970008700439f00000000000080004b810438125ff871cf80e7df000000400821c092ffcb8f7c3ffffcfbef81f7df000400025c0821c092ffc38e7c073ef800000000400025c0025c012ffc10e7c073ef800000200410e0497fe5c73e1ffffe7df7c0fbef800208712e3df0ffffffefff3fffff7df7c0fbe72087024bff2e39f0fffff3efbe07df7c001000097004bff04bff05fffe1cfbe07df7c0010438971cf87ffffff7df9fffffbefbe07df390438f7dffbffcffffffffffdfffffbef9c87de5b8e7c3ffffffbefcfffffdf7df03ef9c021c012ffc17fff97fff87ffff1f7df03ef9c021c73effdf7e7ffffffbffefffffdf7ce43ef2dc73efffffffff7fffffffffeffff7df394e3df7fefbf3ffffffdfff7ffffefbe701f784439f05fffe1ffffdffffc7ffff0fbe701f784439f7dfffefffbffffffdfff7fffbef9ca71efbff7dfffffffffffffffffffdf7fefbc729cfbeffff7ffdffffffefffbfffdf7ce110f7c073ef87ffff1ffffdffffc3fffd07ce110f7c073efbfffff7ffdffffffe7efbff7de394e7df7fffbffffffffff7ffffffffbe71da7be139f7dfffffbffefffffff3f7dffbe71c201cfbe07df7c7ffff0ffff4ffff41ffa401c201cfbe07df7dfffff9fbeffffffe1f38ed3df09cfbefffffdffffffffff9ffeffdf78e104e7df03efbefffffcfdf7ffffff0f9c748e104001f7df03ef9c3fffd07fe907fe9007480004001f7df03efbe7ffff87ce3a7fe920708273ef81f7df7ffffe7ffbffffff87de3a47082000fbef81f7df3ffffc3e71d3ff4903841002000000fbe701f3841ffa401d2001d20001000000000fbe701f38e1ffa481c2081d200010007df7c0fbef9ffffe1f78e9ffa481c208010000007df380f9c70ffd240e1040e900008000000000007ce10070800748000400004000000000000007ce10070820748000400004000000003ef9c07ce387fe920708207480004000000000003e7080384103a4000200002000000000000000001c200010000100000000000000000000000001c200010000100000000000000000001f38401c2081d2000100001000000000000000000e1000080000800000000000000000000000000004000000000000000000000000000000000000400000000000000000000000000000070800040000400000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4637 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4637 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [40, 46, 57, 63, 68, 69, 70, 74]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [75, 77, 79, 80, 84, 85, 91, 97]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [114, 128, 157, 171, 188, 194, 200, 201]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [205, 206, 207, 208, 210, 211, 212, 214]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [215, 216, 217, 222, 228, 229, 230, 231]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [232, 233, 234, 238, 239, 245, 251, 252]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [253, 254, 274, 275, 276, 296, 316, 317]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [318, 319, 336, 338, 339, 340, 341, 342]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [348, 349, 353, 354, 355, 356, 358, 359]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [360, 362, 363, 364, 365, 370, 376, 377]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [378, 379, 380, 381, 382, 386, 387, 393]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [399, 422, 436, 465, 466, 473, 479, 490]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [496, 501, 502, 503, 507, 508, 512, 513]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [517, 518, 524, 530, 547, 627, 633, 634]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [638, 639, 640, 644, 647, 649, 650, 655]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [661, 662, 663, 664, 666, 667, 671, 672]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [678, 684, 707]
theorem t16 : g16.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16]
#print axioms ok
end SevenProof.SerialCore279
