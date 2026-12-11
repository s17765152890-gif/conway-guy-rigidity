import MaskPilot
namespace SevenProof.SerialCore127
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 570, 581, 587, 592]
def d : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000100000000010000100208400000000000000000000000000000010000000000000000000800000000080000801042000000000000000000000000000000080004000000000400004008250000400825008210430840000000000400000000040000400821000000002000020041280002004128041082184200000000002000000000200012004108209400010020940209412cb50209412ca510c218430810000100209400010020940208410ca100080104a0104a0965a810420965288610c218408000080104a000480104a0925208650cb2d4082504b2d44b2d65beb44b29653ca650c21c418250082504b2d4082504b2944328659ea041082596a2594b2df5a2584b29e5328610e20c128041282596a249482594b2db532cf596fad12cb596fad96fadf7f6d94f29f536cf50629c12cb512cb596fad12ca596fa99672cf7d689612cb7d6cb796fbfb6ca594fa9b67a831460965a89652cb7d6cb696cb7d6dbfb67beb7dfdb65beb7dfdb7d7dbff6db7d4dbbf65beb44f2d65beb65beb7dfdb65bcb7dfdb3de5befedb2d65befedbeb6dffb6dbea6dddb3df5a2384b2df5b29e5befedb6f6dbefedfff6df5f6fffb6df5f6ffdb6fedb7ffdb6fed9ffadf5f6d96fadf5f6df7f6fffb6df5b6fffb6fadb7ffdb6fadb7fedf7f6dbff6df7f6cef96fafb4c2196fafb4fb9b7f7db7fedb7f7dbff6dafb6dfff6dafb6fffb6d7db6fffb7f7db7d7dafb4db7d7daffcdbfb6dfff6dbfb6dffb7d7db6fffb7d7db7ffdbfbedb7b6dbfbed3ca6d7da690e22d7de6dddb2bedb6ffdb6bedbfbed35a6dbfbed3de6dfdf69ed36dfdf6bed36bed35a7916bed37eed95f6db7fedf5f6dfdf6bed36dfdf6bef36fedb5f69b4b69b5f69a5348ad34831460af36caf94d29b6fefb4f69b5f69a4348b5f79a734cafb4d29a45afb4d69a4569a41ca30579b657ca794db7f7dafb4dafb4d69a45afb4d79a656da694d2094922b4d20a4100a418238430a653ca690d22d7da694d22b4d2084102bcd30a6114a690520815a69052080520c11c2185329e534a6916bed35a6915a690520815a698530825248290400900029040080000810c2184308a534821040ad348290402904008004298410820148200400014820040000408610c2184529a414820569a4148201482004000148208410024000200000000020000000000210c2084100a410020000a4100200002000000004208010000100000000010000000000108610420805208010000520801000010000000001000080000000000000000000000000000002104008000080000000008000000000000000000400000000000000000000000000000010820040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4393 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4393 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [1, 2, 3, 4, 7, 8, 10, 13]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [19, 21, 27, 30, 32, 33, 39, 43]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [44, 47, 50, 58, 64, 67, 70, 81]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [84, 87, 90, 98, 104, 107, 118, 121]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [124, 127, 129, 135, 138, 141, 144, 158]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [161, 164, 167, 169, 175, 178, 181, 195]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [198, 201, 204, 206, 212, 215, 218, 221]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [235, 238, 246, 252, 255, 258, 264, 266]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [272, 275, 277, 283, 286, 288, 289, 292]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [295, 298, 304, 306, 312, 315, 317, 328]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [329, 332, 335, 343, 346, 349, 352, 366]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [369, 372, 375, 383, 386, 389, 392, 403]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [406, 412, 414, 420, 423, 426, 429, 443]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [446, 452, 454, 460, 463, 466, 480, 483]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [491, 497, 500, 503, 506, 511, 514, 517]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [520, 523, 531, 537, 540, 542, 543, 548]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [549, 551, 553, 554, 557, 560, 562, 568]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [571, 573, 574, 577, 579, 580, 582, 583]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [584, 585, 589, 591, 595, 597, 600, 602]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [608, 613, 614, 617, 620, 624, 628, 631]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [634, 635, 637, 639, 645, 648, 651, 654]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [657, 668, 671, 674, 677, 679, 685, 688]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [691, 699, 705, 708, 710, 711, 714, 716]
theorem t22 : g22.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22]
#print axioms ok
end SevenProof.SerialCore127
