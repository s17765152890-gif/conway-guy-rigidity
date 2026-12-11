import MaskPilot
namespace SevenProof.SerialCore161
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 570, 581, 587, 590, 592]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000010000000000000010020940000000000000000000000000000001000000000000000000080000000000000080104a0000000000000000000000000000000800040000000000000040082500000000040082504b2d40000000000400000000000000400825000000000000020041280000000020041282596a00000000002000000000000002004128209400000000100209412cb5000100209412cb596fad00000100209400000000100209412cb50000000080104a0965a800000104a0965acb7d680000080104a00000000080104a0965acb2d400040082504b2d65beb4082504b2d65beb7d7da440082504b2d400040082504b2d65beb40000041282596b2df5a040082596b2df5bebed220041282596a00000041282596b2df5b6fad0209412cb596fadf7f6d12cb596fadf5f6bfd3689412cb596fad0209412cb596fadf7f6910020965acb7d6fbfb689412cb7d6fafb5f69b44a0965acb7d6800020965acb7d6fbfb7dfdb44b2d65beb7d7dbffedb65beb7d7dbfb4debf45b2d65beb7d7db44b2d65beb7dfdbffeda2504b2df5bebedfff6db2d65bebfdfda6b4da2d96b2df5bebed22004b2df5befedfdf6fffb6d96fadf5f6bedb7fffb6df5fefedf5f6d17ebd96fadf5f6bfd36d96fadf7f6fefb7ffdb6cb596faff5f6dbfffdb6fadf7f6fefb482916cb7d6fafb5f69b44a096fbfb7f7dafb6dfffedb7d7fafb4d69b6dfff6fbfb7f7dafb4db65feb7d7dafb4debf45b7d7dbfbfd7db6ffff6dbeb7d7dafb4db6fffb7dfdbfbed7da6900225bebed7da6b4da2d96b2dfdfebed35a6db7ffdbebed7da690522dbffedfdf6bed35a6916df5f6bed35a6d17ebd96fedf5f6bed36dbffedf5f6bed35a6916dfdf6fefb5f69ad34820000b5f69ad3482916cb7d6fafb5f69a4148b6fefb5f69ad34820044b7f7dafb4d69a4148205afb4d69a4148b65feb7d7dafb4d69a45b7f7dafb4d69a4148205afb6d7da6b4d20a410000002b4d20a4100225bebed7da6b4d2080102d7da6b4d20a410000016bed35a69052080100015a69052080112df5f6bed35a690520816bed35a69052080100015a69ad348290400800000000290400800000b5f69ad3482904000000ad34829040080000000569a41482004000000001482004000005afb4d69a41482004000569a414820040000000014820a4100200000000000000200000000002b4d20a41002000000000a410020000000000000520801000000000000001000000000015a690520801000000000520801000000000000001000080000000000000000000000000000002904008000000000000008000000000000000000400000000000000000000000000000014820040000000000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4433 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4433 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [1, 7, 10, 12, 18, 21, 23, 24]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [27, 30, 32, 33, 34, 36, 37, 39]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [41, 42, 43, 44, 45, 47, 48, 50]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [53, 59, 67, 70, 78, 84, 87, 89]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [95, 98, 101, 104, 121, 124, 127, 130]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [136, 138, 147, 149, 155, 158, 160, 161]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [164, 166, 169, 171, 172, 175, 178, 181]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [184, 198, 201, 207, 215, 218, 226, 232]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [235, 237, 243, 246, 248, 249, 252, 255]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [258, 261, 262, 264, 273, 275, 278, 284]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [286, 292, 295, 297, 303, 306, 308, 309]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [312, 317, 319, 326, 328, 329, 330, 332]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [335, 338, 344, 346, 352, 355, 363, 372]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [374, 380, 383, 386, 389, 406, 409, 412]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [415, 421, 423, 426, 432, 434, 440, 443]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [445, 451, 454, 456, 457, 460, 463, 466]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [469, 483, 486, 492, 500, 503, 511, 517]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [520, 522, 528, 531, 533, 534, 537, 539]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [540, 542, 543, 544, 545, 546, 547, 548]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [549, 551, 553, 554, 555, 557, 558, 560]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [563, 569, 571, 577, 580, 582, 588, 591]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [597, 599, 602, 604, 605, 608, 611, 613]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [614, 615, 617, 620, 623, 624, 626, 629]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [631, 634, 635, 637, 640, 648, 657, 659]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [665, 668, 670, 671, 674, 676, 679, 681]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [682, 685, 688, 691, 694, 708, 711, 717]
theorem t25 : g25.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25]
#print axioms ok
end SevenProof.SerialCore161
