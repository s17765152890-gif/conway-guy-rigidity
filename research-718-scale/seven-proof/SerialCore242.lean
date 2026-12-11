import MaskPilot
namespace SevenProof.SerialCore242
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 550, 587, 590, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000010000000001000000000930000000000000000000000000000001000000000000000000000000000000000000100000000000000000008000000000800000000498000000040000000024c000000024c080000126dc000000000400000000040000000024c000000000000000400000000040000400024c000000020000000012600000001260400000936e00000093020000049b720000049b72600004dbf600000000930000000093020001049b700001000010000930001000093000930049b700000049810000024db90000024db93000126dfb0000126dc98000136fd98100136fddb800137fdd080000126dc80004126dc98024d36fd80024c0024c0126dc024c0126dc126dc936fd80000936e4c00009b7ecc00049b7eedc004dbfee84004dbf76e4004dff76e4c04dfff7ec000dfbf72600104dbf6600934dbf76e49b7dff74049b7049b704dbf649b724dbf74dbf66dff7400026dfbb700126ffbb700136fffbf60137fdfb930137ffdfb30137ffdfbb7037ffffba00077efddb824d37fddb926df7ffdfb36fffefdc136fd936fd937fdd36fd9b7ffdf7fd9bfefdc0009bffefd804dbffefdc04dfffffdd04dfff7eedc0dfbffeedc0dfffffefd81dfff7ee0005dfff7ec9b7dfff7ecdbffffffecdff7dfbf64dff74dff66dfff7dff66fffffffb66fffbf60006fdfff74137ffffff7037efffbf7037effffbf6077efffbf6077ffffff64177ffdfb00037efffb36fffffffb37fdf7ffdb37fd977fd937efdf7fd9bffffffed9bf7ffdf6c9bf7ffdd0003bf7ffdc0dfbfffffd81dbbffefd81dbbf7ffd905dfffffd901dfbffed900dfbffec8001dfbfecdff7dfff6cdfb65dff64dfb64dfb641dfbfffb66fdfff7db24eddff65920eddfbf70002efffff6076efdfff64066fdfff64064efdff64037efffb640076effb240076efdb2000177fdb37ed977ed9276c937ed9076c9076c90177fdf6c93b77ed96480337ed904003277efd8001bf7ffd90193b77fd90013b77ed90010bbfed9001dbbf6c900019bf6c8000193b6480000dfb649db241db24019201db24019200192000dfb659200c9db24100009db240000085dff64000eddfb640040cdfb640000c9db2400006fdb2400064ed92000004ed920000040c900000076c900648006480004000648000400004000076c904000206480000000648000000037ed900003276c900000276c90000020648000003b64800001032400000003240000000020000000192000100001000000000100000000000000019200000000100000000010000000001db24000008192000000019200000000100000000c9000000000800000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000064800000000400000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4575 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4575 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [9, 16, 19, 20, 21, 22, 23, 24]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [28, 35, 49, 56, 59, 60, 61, 62]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [63, 64, 68, 96, 99, 100, 102, 103]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [104, 105, 106, 108, 112, 126, 133, 136]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [137, 138, 139, 140, 141, 142, 143, 144]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [145, 146, 147, 148, 149, 152, 159, 173]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [176, 177, 180, 183, 213, 216, 217, 220]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [230, 236, 250, 253, 256, 257, 260, 270]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [273, 274, 276, 280, 290, 293, 294, 296]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [297, 300, 307, 314, 320, 330, 333, 334]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [337, 367, 370, 373, 374, 377, 384, 398]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [404, 407, 410, 411, 413, 414, 417, 424]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [438, 442, 444, 445, 446, 447, 448, 449]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [450, 451, 452, 453, 454, 455, 456, 457]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [461, 468, 482, 486, 487, 488, 489, 490]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [491, 494, 501, 526, 529, 530, 531, 532]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [533, 534, 538, 541, 545, 559, 566, 569]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [571, 572, 573, 574, 578, 585, 606, 609]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [610, 612, 613, 614, 615, 616, 618, 622]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [646, 649, 650, 652, 653, 654, 655, 656]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [657, 658, 662, 669, 683, 686, 689, 690]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [692, 693, 694, 695, 696, 697, 698, 699]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [702, 709]
theorem t22 : g22.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22]
#print axioms ok
end SevenProof.SerialCore242
