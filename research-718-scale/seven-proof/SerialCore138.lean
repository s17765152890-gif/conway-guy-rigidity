import MaskPilot
namespace SevenProof.SerialCore138
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 570, 587, 590, 594]
def d : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000040000000004000040002440000000000000000000000000000004000000000000000000200000000020000200012200000000000000000000000000000020001000000000100001000091000100009100091004991000000000100000000010000100009100000000800008000488000800048810488024c88000000000800000000080004800048802440004000244002440126440244092644126441326400004000244000400024400244012644020001220412200932241220493224d3220993200002000122001200012200932009322499100910249910499124d992499126d9914c99044c910009100499100910049910499124c990488124c8934c8926cc934c8936cc9b74c822648800488024c8824c8024c8926cc9264c93664926449b664936649b764db664dbb6655324411264412644136641264493664d32649b324d3224db326df324dbb26dd326ddb32ed9220893220932209b3249b3249b326d9b24d9926dd926d9936fd936dd936ed9b7ed9976cd994499104d9904d9924dd934d9936cd9b7cc936ec9b74c9b7ecdbf6c9b76cdbb64cbb66ccb24c8826cc826cc926ec9b66c9b66cdbf649b764dbb64dbf66dfb66dfb66ddb367db3665937641366413764d3764db366df366dfb36fdb26ddb36ed936fdb37ed936ed9b36c9b32c9bb20993209bb2699b26d9b36ed936fd9b7ed936ed9b76c9b7ed9bf6cd9f6cd9b64dd964dd904cd904dd934cd9b7cd9b76cdbf6cdbf6cdfb64dbb64ddb24dfb66cdb26cdb26ec9266c8266c822649a66cdba64dbb66ddb26dfb66fdb265db26ed9267db366d933659376493364133641132453366dd336fdb36ed9376d937ed9336c9376c933649b36c99b2499b2499b20899208992208936e99b76c9976c9bb6499f6c99b648996499b24c9964cd9244c904cd9044c9044c910449954cdbb64cdb64ddb24cd924cdb244c924cd9264c9266c9226480264822648022400224c88265db266d922659266c9226592264902241326491324113240112011324011200112644132651336c9132493364913241132481120113248992009920089000090008900008000099320899648992408904899200890408900008044c900448004480004000448000400004c99044c9044c920448044c90044800448000400044802240002400020000000002000000000226480224102240002000224000200002000000011200010000100000000010000000001132401120011200010001120001000010000000001000080000000000000000000000000000008900008000080000000008000000000000000000400000000000000000000000000000044800040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4404 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4404 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [1, 2, 5, 6, 8, 9, 10, 11]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [12, 14, 15, 18, 22, 25, 26, 28]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [29, 32, 34, 35, 38, 39, 42, 45]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [46, 48, 49, 52, 55, 58, 59, 62]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [65, 66, 69, 72, 76, 79, 82, 83]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [85, 86, 89, 92, 99, 102, 103, 106]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [109, 116, 119, 122, 123, 125, 126, 129]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [132, 136, 139, 142, 143, 146, 149, 153]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [156, 159, 160, 162, 163, 166, 169, 176]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [179, 182, 183, 186, 193, 196, 199, 200]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [203, 206, 207, 213, 216, 219, 220, 223]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [226, 227, 230, 233, 236, 237, 239, 240]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [243, 247, 250, 251, 253, 256, 257, 259]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [260, 263, 267, 270, 271, 273, 274, 275]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [276, 277, 279, 280, 283, 284, 287, 290]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [291, 293, 294, 295, 296, 297, 299, 300]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [303, 307, 310, 311, 313, 314, 317, 319]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [320, 323, 324, 327, 330, 331, 334, 337]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [343, 344, 347, 350, 351, 354, 357, 361]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [364, 367, 368, 371, 374, 381, 384, 387]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [388, 391, 394, 401, 404, 407, 408, 411]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [418, 421, 424, 425, 427, 428, 431, 434]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [438, 441, 444, 445, 447, 448, 451, 455]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [458, 461, 462, 464, 465, 467, 468, 471]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [478, 481, 484, 485, 488, 491, 492, 495]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [498, 501, 502, 504, 505, 508, 511, 512]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [515, 518, 521, 522, 524, 525, 528, 532]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [535, 536, 538, 539, 541, 542, 544, 545]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [548, 549, 552, 555, 556, 558, 559, 560]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [561, 562, 564, 565, 568, 569, 572, 575]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [576, 578, 579, 580, 582, 584, 585, 586]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [588, 589, 595, 596, 598, 599, 602, 604]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [605, 608, 609, 612, 615, 616, 619, 622]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [626, 628, 629, 632, 633, 635, 636, 639]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [642, 646, 649, 652, 653, 656, 659, 663]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [666, 669, 670, 672, 673, 676, 679, 686]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [689, 692, 693, 696, 703, 706, 709, 710]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [712, 713, 716, 717]
theorem t37 : g37.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37]
#print axioms ok
end SevenProof.SerialCore138
