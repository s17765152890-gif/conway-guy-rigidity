import MaskPilot
namespace SevenProof.SerialCore185
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 550, 570, 581, 587, 592, 593]
def d : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000004000040082180000000000000000000000000000004000000000000000000000000000020000200410c0000000000000000000000000000002000000000000000000000001000010020960208610c31c00000000000000000001000010020860000000000000000008000080104b0104308618e00000000000000000000800008010430000000000000000004008258082584b2df430c718e38c00000000040000400825808218430c7000000000000200412c0410c2596fa18638c71c600000000020000200412c0410c21863800000000000100209612cb7d2cb7d6fbff638e71c718400010020960209612cb7d0c31c638e300000008010430965be961aeb7dffb1c738e38c2000080104b010430965be8618e31c71800000040082184b2df5beffdbeffdffffd71ce38c30c0082584b2df4b2df5beffd8e39c71c610000410c2586badf7fedf5feffffeb8e71c618600410c2596fa186badf7fec71ce38e308000208612c35d6fbff7ffff7ffffff7fae31c718618612cb7d6fbff6fbff7ffff5c738e30c30020961aeb7d7fbffffbffffffffd718e30c30c30861aeb7dffb1d7fbffffae39c718618010430d75bebfdffffffffffffffbed758618e38c30d75beffdffffdffffffdfeb8c71c6186184b2df5feffffffffffffffdfebac308618618638c75feffffebaffffeff5c638c30c30c2186baff7fffffffffffffeff5f69a430c30c71c63aff7ffffff7ffff7fefb5d618638e30c35d6fbffffffffffffff7fafb5d618410030c31c738ebffffbfd71bff7daeb0c218618618e31d7ffffffffbffffbfd7daeb0d208018618e39c75ffffdffbedffbed7da690c30c31c718ebfdffffffdffffdffbed758690c208000218e38e71c6ffdf6bac30bed348610400c30c71ce3affffeff5f6ffdf6bac348610400010c71c738e37fefb5f69a5f69a4348200618638e71d7ffff7fefb7fefb5f69a4308200400000031c718e30c2fb4d2184101a4100200008638e39c71bff7daeb0d2fb4d2184100200000018e38c718617da690d2080d208010000431c71ce38dffbed7da697da690d2080100000000000038c30861040690400800008000000000c71c638c30bed348610406904008000000000001c618430820348200400004000000000638e31c6185f69a43482034820040000000000000000018410020000200000000000000000000e30c2184101a4100200002000000000000000000c208010000100000000000000000000718610c2080d208010000100000000000000000000000080000000000000000000000000000006104008000080000000000000000000000000000400000000000000000000000000000030820040000400000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4476 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4476 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [2, 4, 24, 33, 35, 39, 40, 41]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [44, 45, 46, 50, 51, 52, 55, 56]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [57, 58, 61, 62, 63, 64, 67, 68]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [69, 70, 73, 74, 75, 76, 79, 80]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [81, 82, 84, 85, 86, 87, 90, 91]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [92, 93, 96, 98, 102, 104, 113, 172]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [181, 183, 189, 192, 194, 195, 198, 200]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [201, 203, 204, 205, 206, 209, 210, 211]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [212, 215, 216, 217, 218, 221, 222, 223]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [224, 227, 228, 229, 233, 234, 235, 239]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [240, 241, 244, 245, 246, 250, 252, 261]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [289, 309, 320, 326, 329, 331, 335, 337]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [340, 341, 342, 343, 346, 347, 348, 349]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [352, 353, 354, 358, 359, 360, 364, 365]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [366, 369, 370, 371, 372, 375, 376, 377]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [378, 381, 383, 387, 389, 392, 398, 457]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [466, 468, 474, 477, 479, 483, 485, 488]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [489, 490, 491, 494, 495, 496, 497, 499]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [500, 501, 502, 503, 505, 506, 507, 508]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [509, 511, 512, 513, 514, 517, 518, 519]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [520, 523, 524, 525, 526, 529, 530, 531]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [535, 536, 537, 541, 542, 546, 547, 548]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [552, 554, 574, 583, 585, 589, 591, 605]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [611, 614, 616, 620, 622, 625, 626, 627]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [628, 631, 632, 633, 634, 636, 637, 638]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [639, 642, 643, 644, 645, 648, 649, 650]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [651, 654, 655, 656, 657, 660, 661, 662]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [663, 666, 667, 668, 672, 673, 674, 677]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [678, 679, 683, 685]
theorem t28 : g28.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
#print axioms ok
end SevenProof.SerialCore185
