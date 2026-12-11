import MaskPilot
namespace SevenProof.SerialCore186
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 550, 570, 581, 587, 592, 594]
def d : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000010000100208500000000000000000000000000000010000000000000000000000000000080000801042800000000000000000000000000000080000000000000000000000040000400825408214438a5400000000000000000004000040082140000000000000000020000200412a0410a21c52a000000000000000000020000200410a0000000000000000010020950209512ead50e29d53ea94000000001000010020950208510e29500000000000080104a8104289756a8714ea9f54a0000000008000080104a8104288714a80000000000040082544bab54bab757faf54fabf55f2840004008254082544bab5438a754faa5000000200410a25d5aa5c5babfd7aa7d5faaf942000200412a0410a25d5aa1c53aa7d52800000100208512eadd7fefd5febfd7fefd57eaf947180209512ead52eadd5febd53eafd57ca1000104289716ebff7eadf5febff7eabf57ca38c0104289756a8716eaff5ea9f57eabe50800082144b8b757fbff7ffff5ffbff5febe55ce38c3144bab757fbf57faff5ffbf55fabe51c600825c5bab7dffbffffaffdffbff5f2ae51c618a21c5babfd7aa7d7faffdfaafd5f28e300410e2dd5bebfdffffffffffdffaff5768e31c718e2dd5febfd7fffd7feffd7faf95738e30c512eadf5feffffffffffeffd7fafb4708a30c714ea9f5febff7eabf7febfd7cab947186288716faff5ffbffffffffffbfd7daba4518638e754faff5ffbff5ffff5febfd5da38c71c638b757faffdffffffffffdfebed5da384100638a7d5faafdffaff5f2af5feaed1c228c31c53aa7d7feffdffaffffeffdf6aed1d208031c53eafd57effd7faff57eff576ae914618e39d53ebfd7feffd7ffff7feff5768e914208000853eabf57cabd7fabb470ab5748a104018e29f57eabf7febfd7dabf7febb4748a104000429f55fabe55ebfd5daba55aba4548200c714fabf55fbff5febfd5fbff5daba45082004000000a55f2ae51c2ad5d2284102a41002000214faafd5f2af5feaed1d2ad5d2284100200000052af95728e156ae915208152080100010a7d57eaf957aff576ae956ae91520801000000000000a94708a1040a90400800008000000002957cab9470ab5748a1040a9040080000000000054a384508205482004000040000000014abe55ca3855aba45482054820040000000000000000028410020000200000000000000000002a51c2284102a41002000020000000000000000014208010000100000000000000000001528e1142081520801000010000000000000000000000008000000000000000000000000000000a104008000080000000000000000000000000000400000000000000000000000000000050820040000400000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4477 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4477 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [1, 3, 10, 21, 23, 32, 34, 40]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [41, 43, 45, 47, 51, 52, 54, 56]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [57, 58, 62, 63, 64, 67, 68, 69]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [70, 73, 74, 75, 77, 79, 80, 81]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [83, 84, 85, 86, 90, 91, 92, 94]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [97, 103, 105, 114, 116, 127, 171, 180]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [182, 188, 191, 193, 195, 199, 201, 202]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [204, 205, 206, 208, 210, 211, 212, 215]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [216, 217, 218, 221, 222, 223, 227, 228]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [229, 233, 234, 238, 240, 242, 244, 245]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [251, 253, 262, 264, 275, 286, 288, 306]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [308, 317, 319, 328, 330, 332, 336, 339]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [341, 342, 343, 347, 348, 349, 352, 353]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [354, 358, 359, 360, 364, 365, 366, 369]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [370, 371, 375, 376, 377, 379, 382, 386]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [388, 390, 399, 401, 412, 456, 465, 467]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [473, 476, 478, 480, 484, 487, 489, 490]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [491, 495, 496, 497, 498, 500, 501, 502]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [503, 504, 506, 507, 508, 509, 511, 512]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [513, 514, 517, 518, 519, 523, 524, 525]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [527, 529, 530, 536, 538, 540, 547, 549]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [551, 553, 560, 571, 573, 582, 584, 591]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [595, 597, 602, 604, 613, 615, 617, 621]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [624, 626, 627, 628, 632, 633, 634, 635]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [637, 638, 639, 641, 643, 644, 645, 648]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [649, 650, 651, 654, 655, 656, 660, 661]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [662, 664, 666, 667, 671, 673, 675, 677]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [678, 684, 686, 697, 708]
theorem t27 : g27.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27]
#print axioms ok
end SevenProof.SerialCore186
