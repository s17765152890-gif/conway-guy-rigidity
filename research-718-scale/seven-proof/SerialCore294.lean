import MaskPilot
namespace SevenProof.SerialCore294
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 550, 570, 581, 587, 590, 592]
def d : Nat := 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000400004008250000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000100000000010000100209400010020940209412cb50000000000100000000010000100209400000000000000000000000000000010000000000000000000000000000000004000040082500004008250082504b2d4082504b2d44b2d65beb44000040082500004008250082504b2d4000000000040000000004000040082500000000000000000000001000010020940209412cb50209412cb512cb596fbd12cb596fbd96fadf5f69940209412cb50209412cb512cb596fad10000100209400010020940209412cb5000000000000000004008250082504b2d44b2d65bef44b2d65bef65bef7dfff65beb7dffb7d7daff4db2d44b2d65bef44b2d65bef65beb7d7da650082504b2d4082504b2d44b2d65beb400000000000100209412cb512cb596fbd96fbdf7ffd96fadf7ffdf7feffffedf5f6ffdf6ffd37efd96fbd96fbdf7ffd96fadf7fedf5f6bfd36cb512cb596fbd12cb596fbd96fadf5f69000000000082504b2d65bef65beb7dfff7dffbffffb7d7dbffffbff7dfff7dbff6dfff7dfff65feb7dfff7dffbffffb7d7dbff7dbff4dfbf65bef65bef7dfff65beb7dffb7d7dafb4d200000000412cb596fadf7fedf5f6ffffeffdf7ffdf6bfd37ffdf7ffdb7fedf7ffdf7feffffedf5f6ffffeffdf7ffdf6ffdb7ffdf7ffd97fadf7ffdf7feffffedf5f6ffdf6bed35a690400000000965beb7d7dbff7dafb4dfff7defb4defb4dfbf65ffb7dffb7d7dbffffbff7dfff7daff4dfff7dfff6dffb7dfff7dffbffffb7d7dbffffbff7dfff7dafb4defb4d69a4148200000000012df5f6bed37bed35a6917bed35a6915a6d97fadf5f6ffdf6bed37ffdf7bed37bed37efd97fedf7fedf5f6ffffeffdf7ffdf6bed37ffdf7bed37bed35a6915a6905208010000000000005afb4d69a4569a414820569a41482014cb7d7dafb4defb4d69a45efb4d69a4569b65feb7d7dbff7dafb4dfff7defb4defb4d69a45efb4d69a4569a4148201482004000000000000000015a6905208052080100005208010000116bed35a6915a690520815a69052080532df5f6bed37bed35a6917bed35a6915a690520815a6905208052080100001000000000000000000000014820040000400000000040000000000569a41482014820040001482004000045afb4d69a4569a414820569a41482014820040001482004000040000000000000000000000000000000010000000000000000000000000000000520801000010000000001000000000015a690520805208010000520801000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000014820040000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4698 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4698 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [1, 7, 10, 30, 41, 47, 61, 67]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [70, 81, 84, 87, 101, 107, 121, 124]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [125, 127, 136, 138, 141, 147, 161, 167]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [178, 198, 201, 207, 209, 215, 218, 229]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [235, 238, 240, 246, 249, 251, 252, 255]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [257, 260, 262, 263, 266, 268, 269, 271]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [272, 273, 274, 275, 277, 278, 279, 280]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [281, 282, 283, 284, 286, 287, 288, 289]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [290, 291, 292, 293, 294, 295, 296, 297]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [298, 299, 300, 301, 302, 303, 304, 305]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [306, 307, 308, 309, 310, 312, 313, 315]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [318, 319, 321, 324, 330, 332, 335, 341]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [343, 349, 352, 363, 369, 372, 374, 380]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [383, 385, 386, 389, 403, 409, 414, 420]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [423, 425, 426, 429, 434, 440, 443, 445]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [446, 449, 456, 463, 466, 467, 469, 480]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [483, 489, 500, 503, 509, 511, 517, 520]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [540, 551, 557, 571, 577, 580, 582, 591]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [597, 611, 617, 631, 634, 637, 648, 651]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [657, 671, 677, 688, 708, 711, 717]
theorem t19 : g19.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19]
#print axioms ok
end SevenProof.SerialCore294
