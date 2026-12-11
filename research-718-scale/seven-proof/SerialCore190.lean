import MaskPilot
namespace SevenProof.SerialCore190
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 550, 570, 581, 590, 593, 594]
def d : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000010000100201300000000000000000000000000000010000000000000000000000000000080000801009800000000000000000000000000000080000000000000000000000040000400804c0805c0984dc000000000000000000040000400804c000000000000000002000020040260402e04c26e0000000000000000000200002004026000000000000000001002013020170261772617f26e37600000000100001002013020170261370000000000008010098100b8130bb930bf9371bb000000000800008010098100b81309b800000000000400805c0985dc985fc9bdfd9b9ff9bb1d9000400804c0805c0985dc985fc9b8dd800000200402e04c2ee4c2fe5defecdcffcdd8ec80020040260402e04c2ee4c2fe4dc6ec00000100201702617f26f7f6ef7fe6effe6ecffcec96420170261772617f26f7f66e7fe6ec76400100b8130bf977bfb773ff7f7ff3767fe764b2100b8130bb930bf937bfb373ff3763b2000805c0985fcbbdffbbbffbfbfffbb3ff3b27f4b25d0985fc9bdfd9bdff9bbff9bb3ff3b2590805c2fe5dcffdfdffdfd9ffff9ff9d93fa592e84c2fe4defecdcffcddffcdd9ff9d92c8402e17f2ee7fefeffffecffffcffdec9fd2c97d2697f26f7fe6effe6efffeecffcec9fd2c9742617f3ff7f67fffe7fffe6feffcfe8642e934bf9373ff377ff3767ff767fe764fe964ba130bf9ffbfb3ffff3ffff37f7fe7f4321749a5fc9b9ff9bbfffbb3ffbb3ff7b27f4b25f49a5fc9bdff9ffff9bffffbfbff3ba7f43a0109a4dcffcdd9ffdd9ff9d9bfbd93fa190ba4d2fe4dcffcffffcdfdffdfdff9dd3fa1d0084d26e7fe6ecffeecffdecdfdec9fd0c85d2697f26e7fe6efffefeffeeeffdee9fd0c81d0080026e3767fe766fef64fe864ee8640e804269373ff3767ff7f7fe776fef74fe8640e804001371bb3ff3b37f7b27f43277432074021349b9ff9bb3ffbb3ff7bb7f7b27f43207402004000001bb1d93fa193ba1903a01032010020009b8dd9ff9d9bfbdd3fa193ba1903a01002000000dd8ec9fd0c9dd0c81d00819008010004dc6ecffcecdfdec9fd0c9dd0c81d00801000000000000ec8640e8040c80400800008000000006ec764fe864ee8640e8040c8040080000000000076432074020640200400004000000003763b27f4327743207402064020040000000000000000032010020000200000000000000000003b21903a0103201002000020000000000000000019008010000100000000000000000001d90c81d0081900801000010000000000000000000000008000000000000000000000000000000c804008000080000000000000000000000000000400000000000000000000000000000064020040000400000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4481 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4481 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [2, 5, 6, 18, 22, 25, 26, 37]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [38, 42, 45, 46, 48, 49, 57, 59]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [60, 62, 65, 66, 68, 69, 71, 75]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [77, 78, 79, 80, 82, 83, 86, 87]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [88, 89, 91, 99, 100, 111, 119, 122]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [123, 142, 143, 162, 163, 166, 174, 185]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [186, 194, 196, 197, 198, 199, 202, 203]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [205, 206, 207, 208, 210, 214, 216, 217]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [219, 220, 223, 225, 226, 228, 236, 237]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [239, 240, 243, 247, 248, 259, 260, 263]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [267, 283, 287, 290, 291, 303, 307, 310]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [311, 322, 327, 330, 331, 333, 334, 342]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [344, 345, 347, 350, 351, 353, 354, 356]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [362, 364, 365, 367, 368, 371, 373, 374]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [376, 384, 385, 387, 388, 391, 396, 407]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [408, 427, 428, 431, 451, 459, 470, 471]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [475, 479, 481, 482, 490, 492, 493, 494]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [495, 499, 501, 502, 503, 504, 505, 506]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [507, 508, 511, 512, 513, 515, 516, 519]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [521, 522, 524, 525, 528, 532, 533, 544]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [545, 548, 552, 555, 556, 568, 572, 575]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [576, 588, 595, 596, 599, 607, 612, 615]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [616, 618, 619, 627, 629, 630, 631, 632]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [635, 636, 638, 639, 640, 641, 643, 647]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [649, 650, 652, 653, 656, 658, 659, 661]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [669, 670, 672, 673, 676, 680, 681, 692]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [693, 712, 713, 716]
theorem t26 : g26.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26]
#print axioms ok
end SevenProof.SerialCore190
