import MaskPilot
namespace SevenProof.SerialCore144
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 570, 590, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000400000000040000400004c00000000000000000000000000000040000000000000000002000000000200002000026000000000000000000000000000000200010000000001000010000130001000013000130001370000000001000000000100001000093000000008000080000980008000098100980009b80000000008000000000800048000498004c000400004c0004c0004dc004c0804dc004dc000dd8000400004c000400024c0024c0026dc020000260402600026e402604026e4c26e0006ec000200002600120001260013600136e0137001302013700137201376013726137700376000774001300093700930009b7009b7009bf60981009b9309b9009bb309b9309bbb71bb0003ba000980049b804d8004db804df804dfb04dd804dc984dd804dd984ddd84dddb8dddc01dd0005dc024dc026dd826dc026fdc26fd826fdd26e4c26ecde6ecc26eedc6eedc6eefd8ee8002ee0126e0136ec137e0137ee137ec137ee9376613766f377613776e3777e3777ec7776017700937609b7609bf749bf709bf779bf749bb771bb379bbb77bbb71bbbf63bbf63bbf64bb8049bb04dbb04dfba4dfb84dfbbcdfba4ddbb8dd9bcdddbbdddf8dddfb1ddfb1ddfb25dd904dd826ddd26fdd26fddc6fdde6fdddeeddc6ecdd8eeddeeefd9eefd8eefd92efd92eed906ec136ee937ee937eee37eef37eeef76ee3766ec776ef777ecf77ec777ec977ec9776c83764137749bf771bf771bf7763f777bb7767b3763bb764bbf67bbf643bf64bbf641bb641bb2403ba4dfbb8dfbb8dfbbb1dbbbddbbb3d9bb1ddbb25dfb3ddfb21dfb25dfb20ddb20dd9201dd00dddc6fddd8fddd8eddd90ddd9ecdd90cdd92efd906fd90efd900fd906ed900ec900ee8002ee37eeec76eec76eec866ecf66ec864ec977ec837ec877ec8076c8376c8076480774001770077763b776437764337640376432764037641bf6403f6403b640036403b240032000bb8001bb1dbbb2193b219bb2013b2193b2010320dfb201db201db20019201d9200190005dc000dd801dd90c9d900dd9009d9001d900819001d900ed9000d9000c900009000c8000080006ec000ec864ec8040c804ec8000c8040c800008076c8006480064800040006400004000376000764007640206400764000640006400004000640032400024000200000000020000000003b2000320103200002000320000200002000000019200010000100000000010000000001d9000190001900001000190000100001000000000100008000000000000000000000000000000c800008000080000000008000000000000000000400000000000000000000000000000064000040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4410 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4410 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [2, 5, 6, 7, 8, 9, 11, 12]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [15, 18, 22, 26, 28, 29, 31, 32]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [35, 42, 46, 48, 49, 51, 52, 55]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [62, 66, 70, 71, 72, 75, 82, 86]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [91, 92, 95, 102, 106, 110, 115, 119]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [122, 126, 130, 131, 132, 135, 139, 142]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [143, 146, 150, 153, 154, 155, 159, 163]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [166, 170, 175, 179, 183, 190, 193, 194]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [199, 203, 210, 213, 214, 215, 219, 223]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [230, 233, 234, 236, 237, 239, 243, 250]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [253, 254, 256, 257, 259, 263, 267, 270]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [273, 274, 276, 277, 278, 279, 280, 283]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [287, 290, 291, 293, 294, 295, 296, 297]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [299, 300, 303, 307, 311, 313, 314, 316]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [317, 320, 327, 331, 335, 336, 337, 340]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [347, 351, 355, 356, 357, 360, 367, 371]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [375, 378, 379, 380, 387, 391, 395, 400]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [404, 407, 411, 415, 418, 419, 424, 427]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [428, 431, 435, 438, 439, 440, 444, 448]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [451, 455, 458, 459, 461, 462, 464, 468]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [475, 478, 479, 484, 488, 495, 498, 499]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [501, 502, 503, 504, 508, 515, 518, 519]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [521, 522, 524, 528, 535, 538, 539, 541]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [542, 543, 544, 545, 548, 552, 555, 558]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [559, 561, 562, 563, 564, 565, 568, 572]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [575, 576, 578, 579, 582, 583, 584, 585]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [586, 588, 596, 598, 599, 601, 602, 605]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [612, 616, 620, 621, 622, 625, 632, 636]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [640, 641, 642, 645, 652, 656, 660, 663]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [664, 665, 669, 672, 676, 680, 685, 689]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [692, 696, 700, 703, 704, 709, 712, 713]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [716]
theorem t31 : g31.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31]
#print axioms ok
end SevenProof.SerialCore144
