import MaskPilot
namespace SevenProof.SerialCore141
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 570, 587, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000010000000001000010000830000000000000000000000000000001000000000000000000080000000008000080004180000000000000000000000000000008000400000000040000400024c000400024c0020c01061c000000000400000000040000400020c000000020000200012600020001260410600830e000000000200000000020001200010600930001000093000930049b700930249b70418700c396000100009300010000930008300498700800049810498024db90418124db830c38061cb000080004980048000498024d8024c3926dc024c0926dc126dc936fd926dc1b6fdc30e58072cd0024c0126dc024c0126dc1261c936e590604936e4d36e49b7ecc30e0db7ee1c72c039668012600936e093600936e49b7e49b72cdbf649b726dbf64dbf66dff76dbf70ffbf71cb34059b7049b704dbf649b724dbf74db966dfb34c3936dfbb7dfb36ffbb71cb87fdfb8e59a02cdb824db826dfb26df926dfbb6fdb36fd9b7fd9b6fddbffddb7fddbfefdffefdc77efd966dc136fd936fd937fdd36fddb7efdf7ecdbfeedc72edfffefff6edff7eff976e3bf7ecb34e09b7ec9b7ec9bfeedbf6edbf7efff66dff76ffb76ffff7ffbf7ffbf7fdfbf7dfbf65dff64dbf64dff74dff76dfbf7dfbf7fffbffdbb7fdfbfe5dbffdfffeddbfefdfb6edfb2effb269cb26ffba6fdbb6fdfbfeddbfffdffedd3fefdff6edffeffff7efdf7efdb77fd977fd937ed937fdd37efdf7efdff7efff7efff7fffb76ffb77fdb37ffbf7edbb7edbbfec9bf6c9bf6c839669bf7ee3b74ffbf7fdbb7ffbfffdba71dbbfed9bf7dfbf6ddfb65dff64dfb64dfb641db34dfbf71dfbffdfbfeddff6ddffeddfb6cdff6cdfb66dfb6efdb24fdb26fdb20ed920ed9a02cd38efdff0e9c76effb66fdf6efdb64e1966fdb34ed977ed9276c937ed9076c9076cd01669c77eff877edb77fdb37ed937edb276c937ed9a76c93f6c93b648036483b648032400b34e01a71c3bf6d838619bf6c93b6593b6490304d3b649c3241db24019201db2401920059a700d3861dfb6c1db24dfb649db241db24819201db24e19200d9200c900009000c90000800069c300e1860ed9240c104ed9200c9040c900008070c900608006480004000648000400034e18070c1076c920648076c90064800648000400064803040002400020000000002000000000386080304103240002000324000200002000000018200010000100000000010000000001c3040182001920001000192000100001000000000100008000000000000000000000000000000c100008000080000000008000000000000000000400000000000000000000000000000060800040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4407 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4407 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [2, 3, 5, 8, 9, 11, 12, 15]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [25, 29, 31, 32, 35, 42, 45, 49]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [52, 55, 62, 69, 79, 82, 86, 89]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [106, 119, 122, 126, 128, 129, 139, 146]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [156, 159, 163, 166, 179, 196, 203, 210]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [216, 223, 230, 233, 236, 240, 250, 253]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [254, 256, 260, 270, 273, 274, 276, 277]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [280, 287, 290, 293, 294, 296, 297, 300]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [310, 314, 316, 317, 320, 327, 334, 340]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [347, 354, 364, 371, 384, 391, 404, 421]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [424, 428, 431, 441, 444, 448, 458, 461]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [464, 465, 468, 481, 488, 495, 498, 501]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [505, 508, 515, 518, 521, 525, 535, 538]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [539, 541, 542, 545, 552, 555, 558, 559]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [561, 562, 565, 572, 575, 578, 579, 582]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [583, 584, 585, 589, 595, 596, 599, 601]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [602, 605, 612, 619, 623, 624, 625, 629]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [632, 636, 638, 639, 649, 656, 666, 669]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [673, 676, 689, 706, 709, 713, 715, 716]
theorem t18 : g18.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18]
#print axioms ok
end SevenProof.SerialCore141
