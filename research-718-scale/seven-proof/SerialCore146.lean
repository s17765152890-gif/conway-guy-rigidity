import MaskPilot
namespace SevenProof.SerialCore146
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 581, 587, 590, 592]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000010000000001000010020940000000000000000000000000000001000000000000000000080000000008000000104a0000000000000000000000000000000800040000000004000040082500004008250082504b2d40000000000400000000040000400825000000002000000041280000004128040082596a00000000002000000000200010004128209400010020940209412cb50209412cb512cb596fad10000100209400010020940209412cb500000104a010020965a810020965a89412cb7d688000000104a000400104a082520965acb2d4082504b2d44b2d65bef44b2d65beb65beb7d7da650082504b2d4082504b2d44b2d65beb440082596a2504b2df7a2504b2df5b2d65bebed328000082596a209482596b2cb5b2df5b6fbd12cb596fad96fbdf7fed96fadf7f6df5f6bfd36cb512cb596fbd12cb596fad96fadf7fe99412cb7d6cb596fbff6cb596fbfb6fadb5f69b65a80012cb7decb2d6cb7d6dbeb6fbff7dffb65beb7dfdb7dffbfffdb7d7dbff6dbff4dfbf65beb65bef7dffb65beb7dfdb7d7dbfffdb2d65befedbef6dfffedbeb6dffb7dffa6b4db2df5a2025beffdb6fadbefedf7f6dfffeffff6df5f6fffb6ffdf7ffdb6fedbfffdf7fed97fadf5f6df7feffff6df5f6fffb6ffdb7fffb6fadb7ffdf7fedbffedf7f6dfdf6ffff682996fafb4ca0b7fffb7dfdb7f7dbffedbff7dfff6dafb6ffff6dffb6fffb7d7db7fffbff7db7d7daff4dbff7dfffedbfb6dfff7dffb6fffb7d7db7fffbfffdb7f7dbfbedafb6dffbed2022d7da6d96b2ffdf6ffdb6bedbfffdb7bedbfbed35a6dfffedf5f6dfdf6bed36ffdf7bed36bed37efd97fedb7fedf5f6dfffeffdf6dfdf6bed36ffdf7fefb6bedb5f69b5a69bdf69a4000ad36cb7d6dafb6fefb4d69b7fefb4d69b5f69a414cbff7dafb4dafb4d69a45efb4d69a4569b65feb7d7db7f7dafb4dbff7defb4dafb4d69a45efb6d7da6d69a6b4d2094822b4d2080000a65bebed35a6d7da690522f7da690522b4d2080116bed35a6915a690520815a69052080532df5f6bed36bed35a6917bed35a6915a690520815a69ad348252082904001000290400000008b5f69a4148ad34820040ad34820040290400000569a41482014820040001482004000045afb4d69a4569a414820569a414820148200400014820a4100040002000000000200000000002b4d2080100a410000000a410000000200000000520801000010000000001000000000015a690520805208010000520801000010000000001000080000000000000000000000000000002904000000080000000008000000000000000000400000000000000000000000000000014820040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4413 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4413 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [1, 7, 10, 12, 13, 16, 17, 19]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [21, 22, 23, 24, 25, 27, 30, 47]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [50, 56, 64, 67, 70, 78, 84, 87]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [101, 104, 107, 118, 124, 138, 141, 144]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [147, 149, 155, 158, 161, 178, 181, 184]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [195, 198, 201, 215, 218, 224, 226, 232]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [235, 238, 255, 266, 272, 275, 278, 284]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [286, 292, 295, 297, 306, 308, 309, 312]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [315, 326, 332, 349, 352, 355, 363, 366]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [369, 372, 386, 392, 403, 406, 409, 423]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [426, 432, 434, 440, 443, 446, 463, 480]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [483, 486, 494, 500, 503, 511, 517, 520]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [523, 525, 531, 534, 537, 540, 551, 557]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [560, 562, 563, 565, 566, 567, 568, 569]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [571, 573, 574, 575, 577, 580, 582, 588]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [591, 597, 600, 603, 604, 606, 609, 611]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [614, 615, 617, 628, 634, 637, 648, 651]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [654, 657, 659, 665, 668, 671, 688, 691]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [694, 699, 705, 708, 711]
theorem t18 : g18.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18]
#print axioms ok
end SevenProof.SerialCore146
