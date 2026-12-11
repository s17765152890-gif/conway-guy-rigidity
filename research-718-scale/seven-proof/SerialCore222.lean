import MaskPilot
namespace SevenProof.SerialCore222
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 550, 570, 587, 590, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000400000000040000400024400000000000000000000000000000040000000000000000000000000000000000004000000000000000000200000000020000200012200000001000010000910001000091020910049910000000001000000000100001000091000000000000000100000000010000100009100000000800008000488000800048810488024c88040002440824401264482440926449a64413264000040002440004000244082444126440000400004000244000400024400244012644020001220412200932241220493224d322499320910249912699124d99269d126d9936e99044c910209100499120911249912699914c990000910009100499100910049910499124c990488124c8934c8926cc934c8936cc9b74c936649a7449b664dbf649b764dbb74dbb665db2441926449a644936649a664db664dbb6655324401264412644136641264493664d32649b324d3224db326df324dbb26dd326ddb36fd926dd936edd36fd9b7edd36eddb76edd76cd996699126d9936f9936dd936ed9b7ed9976cd994499104d9904d9924dd934d9936cd9b7cc936ec9b74c9b7ecdbf6c9b76cdbb74dbf66dfb74dbb76ddbb7dfb76fdbb75dbb76ddbf659b764dba64dbf66dfb66dfb66ddb367db3665937641366413764d3764db366df366dfb36fdb26ddb36ed936fdb37edd36eddb76edf7eddbf6edd76edfb76fdf6eddb76ed976fd9b7ed936ed9b76c9b7ed9bf6cd9f6cd9b64dd964dd904cd904dd934cd9b7cd9b76cdbf6cdbf6cdfb64cbb64ddb34dfb76ddbb75dbb7eddbf7dbb76ddbb65dbf6cdfb65dbb66ddb26dfb66fdb265db26ed9267db366d933659376493364133641132453366dd336fdb36ed9376d933ed9336c9132cd3366dd76eddb76ed976fdb37ed976ed9376c937ed9b76c9976c9bb6499f6c99b648996499b24c9964cd9244c904cd9044c9044c900449954cdbb64cdb64ccb24cd9244cb244c930449b74cdbb65dbb64ddb24dfb64cdb245cb24cd9265db266d922659266c9226592264902241326491324113240112011324011200112000132651332c913249112091324011208112644132ed9336c9172c933649132c913248112099324899648992408904899200890408900008044c900448004480004000448000400004000044c904448204480004000448000400004c99044cb244c920448244c90044820448000402264802241022400020002240002000020000000112000100001000000000100000000000000011200010000100000000010000000001132401120811200010001120001000010000000089000080000800000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000044800040000400000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4552 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4552 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [1, 5, 8, 12, 15, 22, 25, 29]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [32, 39, 45, 48, 52, 55, 59, 62]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [65, 69, 72, 76, 79, 82, 83, 85]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [89, 92, 99, 102, 103, 106, 109, 116]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [119, 122, 123, 125, 126, 129, 132, 136]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [139, 142, 143, 146, 149, 153, 156, 159]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [160, 162, 163, 166, 169, 176, 179, 182]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [183, 186, 193, 196, 199, 200, 203, 206]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [207, 213, 216, 219, 220, 223, 226, 227]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [230, 233, 236, 237, 239, 240, 243, 247]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [250, 251, 253, 256, 257, 259, 260, 263]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [267, 270, 271, 273, 274, 275, 276, 277]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [279, 280, 283, 284, 287, 290, 291, 293]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [294, 295, 296, 297, 299, 300, 303, 307]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [310, 311, 313, 314, 317, 319, 320, 323]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [324, 327, 330, 331, 334, 337, 343, 344]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [347, 350, 351, 354, 357, 361, 364, 367]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [368, 371, 374, 381, 384, 387, 388, 391]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [394, 401, 404, 407, 408, 411, 418, 421]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [424, 425, 427, 428, 431, 432, 434, 438]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [441, 444, 445, 447, 448, 451, 455, 458]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [461, 462, 465, 467, 468, 471, 478, 481]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [485, 488, 491, 495, 498, 502, 505, 509]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [511, 515, 518, 522, 525, 532, 535, 539]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [542, 549, 555, 558, 562, 565, 569, 572]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [575, 579, 582, 586, 589, 595, 599, 602]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [609, 612, 615, 616, 619, 626, 629, 632]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [633, 635, 639, 642, 646, 649, 652, 653]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [656, 659, 663, 666, 669, 670, 672, 673]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [676, 679, 686, 689, 692, 693, 696, 703]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [706, 709, 710, 712, 713, 716, 717]
theorem t30 : g30.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30]
#print axioms ok
end SevenProof.SerialCore222
