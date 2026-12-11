import MaskPilot
namespace SevenProof.SerialCore296
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510, 550, 570, 581, 587, 590, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000040000400824400000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000010000000001000010020910001002091020951269910000000001000000000100001002091000000000000000000000000000000100000000000000000000000000000000040000400824400040082440825449a644825449a7449af74dba640000400824400040082440825449a64400000000040000000004000040082440000000000000000000001000010020910209512699120951269d126bdd36fd926bdd36fdd37efdd76c910209512699120951269d126bdd36e9900001002091000100209102095126991000000000000000040082440825449a7449af74dbf649af74dbf74dfff7dff74dfbf7dfbf75dfbf659a7449af74dbf649af74dbf74dfbf75db2440825449a644825449a7449af74dba64000000000010020951269d126bdd36fdd37ffdf7fdd37efdf7ffdf7fffffefdd77efdf7efd977bdd36fdd37ffdf7fdd37efdf7efdd77efd9669d126bdd36fd926bdd36fdd37efdd76c9000000000825449af74dbf74dfbf7dfff7dffffffbf75dfbffffff7dfff7dfbf75dfff7dff74dfbf7dfff7dffffffbf75dfbf7dfbf65def74dbf74dfff7dff74dfbf7dfbf75dfbf659200000004126bdd37efdf7efdd77effffffdf7ffdf7efd977fdf7ffdd77efdf7ffdf7fffffefdd77effffffdf7ffdf7efdd77ffdf7fdd37efdf7ffdf7fffffefdd77efdf7efd977ac9040000000934dfbf75dfbf7dfbf65dff7dfff65dfb65def74dfbf7dfbf75dfbffffff7dfff7dfbf65dff7dfff75dfbf7dfff7dffffffbf75dfbffffff7dfff7dfbf65dfb65deb24548200000000126dd77efd977ed977ac937ed977ac9172cd37efdd77efdf7efd977fdf7ffd977ed977bdd37efdf7efdd77effffffdf7ffdf7efd977fdf7ffd977ed977ac9172c91520801000000000004cbb65deb245cb24548244cb2454820449b75dfbf65dfb65deb24dfb65deb245cb34dfbf75dfbf7dfbf65dff7dfff65dfb65deb24dfb65deb245cb245482044820040000000000000001132c915208112080100011208010000132ed977ac9172c915209132c9152081126dd77efd977ed977ac937ed977ac9172c915209132c9152081120801000010000000000000000000000448200400004000000000400000000044cb24548204482004000448200400004cbb65deb245cb24548244cb2454820448200400044820040000400000000000000000000000000000000100000000000000000000000000000011208010000100000000010000000001132c91520811208010001120801000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000044820040000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4700 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4700 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [1, 5, 12, 39, 45, 59, 65, 72]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [79, 83, 85, 89, 103, 109, 119, 123]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [125, 126, 129, 136, 143, 149, 163, 169]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [196, 203, 207, 209, 213, 220, 227, 233]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [240, 247, 250, 251, 253, 257, 262, 264]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [267, 268, 270, 271, 273, 274, 275, 276]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [277, 279, 280, 281, 282, 283, 284, 286]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [287, 288, 289, 290, 291, 292, 293, 294]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [295, 296, 297, 298, 299, 300, 301, 302]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [303, 304, 305, 306, 307, 308, 310, 311]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [313, 314, 317, 319, 320, 323, 330, 337]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [341, 343, 347, 354, 361, 367, 374, 381]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [384, 385, 387, 391, 401, 407, 421, 424]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [425, 427, 431, 438, 441, 444, 445, 447]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [451, 456, 461, 465, 467, 468, 471, 478]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [485, 491, 498, 505, 509, 511, 515, 522]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [549, 555, 569, 575, 582, 589, 595, 599]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [609, 615, 629, 633, 635, 639, 646, 653]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [659, 673, 679, 706, 713, 717]
theorem t18 : g18.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18]
#print axioms ok
end SevenProof.SerialCore296
