import MaskPilot
namespace SevenProof.SerialCore158
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 587, 590, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000010000000001000010000930000000000000000000000000000001000000000000000000080000000008000000004980000000000000000000000000000008000400000000040000400024c000400024c0024c0126dc000000000400000000040000400024c000000020000000012600000001260400000936e000000000200000000020001000012600930001000093000930049b700930249b7049b704dbf600010000930001000093000930049b700000049810000024db90000124db93000026dfb000000004980040000498024c0024db926dc024c0926dc126dc936fd926dc9b6fdd36fd937fdd0024c0126dc024c0126dc126dc936fd80004936e4c00049b7ecc0024db7eedc0009bfee8000000936e093000936e49b7049b7ecdbf649b726dbf64dbf66dff74dbf76ffff7dff74dfbf7049b704dbf649b724dbf74dbf66dff7400936dfbb700936ffbb7049b7fffbf60006fdfb80000026dfb26dc126dfbb6fd936ffbb7fd936fddbffdd37fddbfffdf7ffdfffffffefdc77efd936fd937fdd36fddb7ffdf7fddbfefdc126dfffefd926dfffefd936ffffffd90003bf7ec000049bfeedbf64dbffefff64dff7efff64dfff7ffbf7dfff7fffffffffffdfff7dfbf65dff74dff76dfff7dfff7fffffffbf7fffbf64dbffdfff64dbffffff64dffefffb640002effba000136fffbffd937fffffed937ffdffed937effff7effffffff7ffdf7ffdb77fd977fdd37efdf7ffdffffffffffff7ffdf7efff7ffd937ffbf7fd937ffbffed937edbbfec900001bf7ee0004dffffffb64dfbfffdb24dfbfffdb241dfbfeddff7dfff6ddfb65dff64dfb64dfbf71dfbfffffffdfff7dfffeddff65dffeddfb64dff6effb64dfb6efdb241db26fdb2000000efdfb00037effff6c9076effb648076efdb6480177fdb37ed977ed9276c937ed9076c9077efd977fdf7fffb77ed977fdb37ed937edb276c937ed9bf6c9076c93b648006483b648000000bbfec8001dbbf6d920019bf6c9000193b6490000dfb649db241db24019201db240192005dff64dfb65dfb6c9db24dfb649db241db24819201db24ed920019200c900001000c9000000006fdb2000064ed92400004ed920000040c900000076c900648006480004000648000400037ed9076c9076c920648076c900648006480004000648032400004000200000000020000000003b6480000103240000000324000000002000000019200010000100000000010000000001db240192001920001000192000100001000000000100008000000000000000000000000000000c900000000080000000008000000000000000000400000000000000000000000000000064800040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4427 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4427 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [5, 9, 11, 12, 13, 14, 15, 16]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [17, 18, 19, 20, 21, 22, 23, 24]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [25, 26, 28, 29, 32, 35, 49, 62]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [65, 66, 68, 69, 72, 99, 102, 105]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [106, 108, 109, 112, 126, 139, 142, 145]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [146, 148, 149, 152, 159, 176, 183, 216]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [230, 236, 250, 253, 256, 260, 270, 273]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [274, 276, 280, 290, 294, 296, 297, 300]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [307, 314, 320, 334, 384, 398, 404, 411]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [424, 438, 441, 442, 444, 445, 448, 461]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [468, 478, 481, 482, 484, 485, 488, 501]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [515, 518, 521, 522, 524, 525, 528, 535]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [538, 541, 545, 555, 558, 559, 561, 562]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [564, 565, 566, 567, 568, 569, 571, 572]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [573, 574, 575, 576, 577, 578, 579, 580]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [582, 585, 599, 603, 604, 605, 606, 607]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [608, 609, 610, 611, 612, 613, 614, 615]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [616, 618, 619, 622, 649, 652, 655, 656]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [658, 659, 662, 669, 686, 689, 692, 693]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [695, 696, 698, 699, 702, 709]
theorem t19 : g19.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19]
#print axioms ok
end SevenProof.SerialCore158
