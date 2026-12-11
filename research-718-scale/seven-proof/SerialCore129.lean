import MaskPilot
namespace SevenProof.SerialCore129
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 570, 581, 587, 594]
def d : Nat := 0x40000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000001000000000100001002081000000000000000000000000000000100000000000000000008000000000800008010408000000000000000000000000000000800040000000004000040082440004008244082144182040000000004000000000400004008204000000020000200412200020041220410a20c1020000000002000000000200012004102209100010020910209512699120951268d10628d1060900001002091000100209102085106881008010488104a8934c890428934688314688304800008010488004801048892468835449a644825449a7449af74dbb649ab7459a34458a70492440825449a644825449a3441aa34d3a2410a24d3a24d5ba6ddb24c59a3cd1a22c538249220412a24d322491a24d5b26dd1a6bdd36ed926bdd36edd37efdf76cd1f6add1669d134b59269d126bdd36ed926add36e8d356e9f76c931669f76e9bb76ffb668db16e8f34e89a52c934e89356e9b76c9b3669bf76dbb74ffbf7ddb34ffbf7ddbb77dfbf6d9b747daf74dbb649ef74dbb74dfbf7ddb34ddbb7ddba7eddbfed9a76cdbffddbb6edfb7cdba36d5ba7ddb20e59a6ddba2eddbeeddb66cdbfefdff6eddf7effb66ddffefdb76ed9f7fddb6edd3fefdd76cd37efdd76edf77effb66ddb76fff76edbb7fdf36eddb7efff76cdbf6edf76e8fb76ebb6688b36ebb76f8bb77dbb7ed9b77ffbf6ddbb67dff6edbb77ffb76ddb36ffbf77dbb75dfbf659b75dfbfe5dbb6ddff7cdbb76dfbffddb36ffbf7ddbb7fdfbfed9b36ddbbeddba2eddb2cd3826ddf2ed5b62ed9f6fdbb6eddffed9b72cdbfeddbf2eddf6edd966ddf7efd976ed977bc936ed977adf176cdb7efdf76eddf7eff966ddf7eff976edb77ecb366c9b76cbb5648b9649a52c8b9678bb46d8b36ffb76ecbb77cb34649b77cbb5658bb65dab24dbb65deb245cb24d69645cb345dab7c59b77dfbf65dbb65deb24dbb65deb2c5db26d5922c492265922a410224920e51a22c59e2cd1926ddb2ed5922e592284122e5962ac1162c915209132c915208112490728d1162cd176ac936ed977ac9172c915209132c915608b124889040090008904008000090608b14608b1648a104899648a904089040080408b04508204482004000448200400004830458a30458b24548244cb2454820448200400044822041002400020000000002000000000204182284102241002000224100200002000000010208010000100000000010000000001020c11420811208010001120801000010000000001000080000000000000000000000000000008104008000080000000008000000000000000000400000000000000000000000000000040820040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4395 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4395 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [1, 2, 3, 5, 8, 9, 12, 15]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [19, 21, 25, 28, 32, 35, 41, 42]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [43, 45, 49, 52, 56, 62, 65, 69]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [72, 79, 82, 85, 86, 89, 92, 96]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [109, 116, 119, 122, 126, 129, 133, 136]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [139, 140, 146, 156, 159, 163, 166, 169]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [173, 176, 180, 193, 196, 200, 203, 206]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [210, 213, 216, 217, 220, 223, 233, 240]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [244, 250, 253, 257, 260, 264, 266, 270]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [277, 284, 287, 288, 290, 293, 294, 297]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [300, 304, 306, 310, 317, 327, 328, 330]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [334, 337, 341, 344, 347, 350, 354, 364]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [370, 371, 374, 377, 381, 384, 388, 391]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [394, 401, 414, 418, 421, 424, 425, 428]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [431, 441, 448, 454, 458, 461, 465, 468]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [478, 485, 495, 498, 501, 502, 505, 508]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [509, 512, 515, 518, 522, 525, 529, 535]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [538, 542, 545, 549, 551, 552, 553, 555]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [559, 562, 566, 569, 572, 573, 575, 578]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [579, 582, 584, 585, 589, 591, 595, 596]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [599, 602, 606, 612, 613, 615, 619, 622]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [624, 626, 629, 632, 635, 636, 637, 639]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [643, 646, 649, 650, 656, 659, 666, 669]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [673, 676, 679, 683, 686, 690, 703, 706]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [709, 710, 713, 716]
theorem t24 : g24.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24]
#print axioms ok
end SevenProof.SerialCore129
