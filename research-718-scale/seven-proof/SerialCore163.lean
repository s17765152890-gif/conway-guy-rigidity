import MaskPilot
namespace SevenProof.SerialCore163
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 570, 581, 587, 590, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000010000000000000010020910000000000000000000000000000001000000000000000000080000000000000080104880000000000000000000000000000008000400000000000000400824400000000400825449a6440000000004000000000000004008244000000000000200412200000000200412a24d32200000000020000000000000020041222091000000001002095126991001002095126bdd36e9900001002091000000001002095126991000000080104a8934c880000104a8935ee9b74c8000080104880000000080104a8935cc9a64400400825449af74dba64825449af74dfbf75db2400825449a64400400825449af74dba640000412a24d7ba6dd32400825d7ba6fdfbaed9200412a24d32200000412a24d7ba6fdf36e992095126bdd37efdf76c92ebdd77efdd77efd96495126bdd36e992095126bdd37efdf76c90020975ee9bf7efbb6495126bff7eebbf7ecb24a8935ee9b74c80020935ee9bf7effbf7ddb24baf74dfbf75dfbfed935ffbff7dfbf65def649af74dfbf75db249af75dfbf7fdfbfed925449affdfbaefdff6c9af74dfbffdfb2ef5924d7ba6fdfbaed920049aefdfbfefdff7effb64d7fefdd77efd977ffba6fdfffffdf7ec937bdd37efdd77efd964d77effff7effbf7fdb26bdd37efff7ecbbffdd37efdff7efff648a9269bf7eebbf7ecb24a8937ffbf7fdfbf65dffee9bf7ffbf65deb26dff7effbf7fffbf75934dfbf75dfbf65def649bf7dfffffdfb2efff74dfbf75dfbff5936ffbf7fdfbfefdfbac90024dbaefdfb2ef5924d7ba6fdffefd977ac9b7fdfbaefdffac91524dbfefdff7efdd77ac926dd77efd977ac937bdd37efdf7feffd64dbfefdd77efd977ae926ddf7effbf7ecbbd64820009976cbbd648a9269bf7eebbf7feb2454936efbf7ecbbd74820049b77dfbf65deb2454824cbb65deb2454934dfbf75dfbf75deba49b77dfbf65deb2454824cbb67dfb2ef5922a41000002265922a410024dbaefdfb2ef5d20801265db2ef5922a410000132ed977ac91520801001132c9152080126dd77efd977ac91520932ed977ac91520801001132c99d648a90400800000000890400800009976cbbd648a90400000899648a90400800000044cb24548200400000000448200400004cbb65deb2454820040044cb24548200400000000448222410020000000000000020000000002265922a4100200000000224100200000000000011208010000000000000010000000001132c91520801000000001120801000000000000001000080000000000000000000000000000008904008000000000000008000000000000000000400000000000000000000000000000044820040000000000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4435 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4435 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [1, 5, 12, 19, 22, 23, 25, 28]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [29, 31, 32, 34, 35, 37, 39, 41]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [42, 43, 45, 46, 48, 49, 52, 65]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [72, 82, 89, 96, 99, 100, 102, 106]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [119, 123, 125, 126, 129, 136, 149, 156]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [159, 160, 162, 166, 171, 173, 176, 177]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [179, 180, 183, 186, 196, 203, 213, 220]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [237, 244, 248, 250, 253, 254, 256, 257]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [260, 262, 263, 266, 273, 280, 284, 286]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [290, 297, 304, 307, 308, 310, 314, 319]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [324, 327, 328, 330, 331, 333, 334, 337]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [344, 350, 374, 381, 384, 385, 387, 391]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [404, 408, 410, 411, 414, 421, 428, 432]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [434, 438, 445, 456, 458, 461, 462, 464]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [465, 468, 471, 481, 488, 498, 505, 515]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [522, 529, 533, 535, 538, 539, 541, 542]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [544, 545, 546, 547, 548, 549, 551, 552]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [553, 555, 556, 558, 559, 562, 565, 569]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [571, 575, 582, 589, 595, 599, 604, 606]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [609, 610, 612, 613, 615, 616, 618, 619]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [622, 624, 629, 633, 635, 636, 639, 646]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [659, 666, 669, 670, 672, 676, 681, 683]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [686, 687, 689, 690, 693, 696, 706, 713]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [717]
theorem t23 : g23.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23]
#print axioms ok
end SevenProof.SerialCore163
