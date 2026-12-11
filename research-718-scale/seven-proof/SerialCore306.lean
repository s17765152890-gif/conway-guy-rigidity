import MaskPilot
namespace SevenProof.SerialCore306
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 550, 570, 587, 590, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000040000400024c00000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000010000000001000010000930001000093000930049b70000000001000000000100001000093000000000000000000000000000000100000000000000000000000000000000040000400024c000400024c0024c0126dc024c0126dc126dc136fd8000400024c000400024c0024c0126dc000000000400000000040000400024c000000000000000000000100001000093000930049b700930049b7049b704dbf649b704dbf74dbf64dff7400930049b700930049b7049b704dbf600010000930001000093000930049b70000000000000000400024c0024c0126dc126dc136fd926dc136fd936fd937fdd36fdd37ffdf7fdd37efdc126dc136fd926dc136fdd36fd937fdd0024c0126dc024c0126dc126dc136fd800000000010000930049b7049b704dbf64dbf64dff64dbf64dff74dff74dfff7dfff7dffffffbf71dfbf64dbf64dff74dbf74dfff7dff74dfbf7049b704dbf649b704dbf64dbf64dff640000000024c0126dc136fd936fd937fd937fd937fd937fdd37ffdf7ffdf7fffffffffffffdf7efd977fdd37fdd37ffdf7ffdf7fffffefdc77efd936fd937fd936fd937fd937fd937ed90000000049b704dbf64dff64dff64dff64dff64dff74dfbf7dffffffffffffff7dfff7dfff65dff74dfff7dfff7dffffffffffffff7dfbf65dff64dff64dff64dff64dff64dfb641db240000000136fd937fd937fd937ed937fd937ed937efdc77effffffdf7ffdf7ffd977fd977fdd37efdf7fffffffffffffdf7ffdf7ffd977fd937fd937fd937fd937ed937ed9076c900648000000004dff64dfb64dfb641db24dfb641db241dfbf65dff7dfff65dfb65dff64dfb64dfbf71dfbffffff7dfff7dfff65dff65dff64dfb64dff64dfb64dfb641db241db2401920001000000000037ed9076c9076c900648076c9006480177fd937ed977ed9076c937ed9076c9077efd977fdf7ffd977ed977fd937ed937ed9076c937ed9076c9076c9006480064800040000000000000001db24019200192000100019200010000dfb641db241db24019201db240192005dff64dfb65dfb641db24dfb641db241db24019201db240192001920001000010000000000000000000000648000400004000000000400000000076c900648006480004000648000400037ed9076c9076c900648076c90064800648000400064800040000400000000000000000000000000000000100000000000000000000000000000019200010000100000000010000000001db2401920019200010001920001000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000064800040000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4712 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4712 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [5, 9, 11, 12, 15, 29, 35, 49]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [55, 113, 119, 126, 133, 136, 137, 139]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [143, 153, 156, 157, 159, 160, 163, 173]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [176, 177, 179, 180, 183, 193, 196, 197]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [199, 200, 203, 213, 216, 217, 219, 220]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [223, 233, 236, 237, 239, 240, 243, 250]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [253, 256, 257, 259, 260, 261, 262, 263]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [267, 270, 273, 274, 276, 277, 279, 280]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [281, 282, 283, 284, 286, 287, 288, 289]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [290, 291, 292, 293, 294, 295, 296, 297]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [298, 299, 300, 301, 302, 303, 304, 305]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [306, 307, 308, 309, 310, 311, 313, 314]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [317, 320, 327, 330, 331, 333, 334, 337]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [347, 350, 351, 353, 354, 357, 367, 370]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [371, 373, 374, 377, 384, 387, 390, 391]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [393, 394, 397, 407, 410, 411, 413, 414]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [417, 424, 427, 430, 431, 434, 437, 444]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [451, 455, 456, 457, 461, 468, 495, 501]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [515, 521, 535, 538, 539, 541, 545, 555]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [558, 559, 561, 565, 575, 579, 582, 585]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [599, 605, 663, 669, 683, 689, 703, 706]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [707, 709, 713]
theorem t21 : g21.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21]
#print axioms ok
end SevenProof.SerialCore306
