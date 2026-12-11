import MaskPilot
namespace SevenProof.SerialCore228
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 550, 570, 590, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000400000000040000400004c00000000000000000000000000000040000000000000000000000000000000000004000000000000000000200000000020000200012600000001000010000130001000013020130001370000000001000000000100001000013000000000000000100000000010000100009300000000800008000098000800049810498004db80400004c0804c0004dc804c0804dc984dc000dd8000400004c000400004c0804c4004dc000040000400004c000400024c0024c0026dc020000260402600126e412604136e4d36e0137ec130201372613720137661772613776e3760007742013000137201312013726137300376000130001300093700930009b7009b7009bf60981009b9349b904dbb34db934dfbb7dfb04dfba5dc984dd9bddd985dddb9fddb8dddfb1dd0805dc984dc804dd984dcd84dddb8dddc01dd0004dc024dc026dd826dc026fdc26fd826fdd26e4d26ecdf6ecd37eedf7eedf7eefffee9776ee7f66f7776eff76e7f77eeff7ec777ee9772613766f377613776e3777e3777ec7776017700937609b7609bf749bf709bf779bf749bb771bb37dbbb7ffbb7dfbbfffbbfffbbffdbb9fd9bb3fdbbfddfbbfdfbbfdfbbfffba5ddbb8dd9bcdddbbdddf8dddfb1ddfb1ddfb25dd904dd826ddd26fdd26fddc6fdde6fdddeeddc6ecdd8eedffeefffeefffeefdfeefff6eedfe6ecff6eedffeeff7eefffeefffeefff6ee3766ec776ef777ecf77ec777ec977ec9776c83764137749bf771bf771bf7763f777bb7767b3763bb774bbfffbbf7fbbf7fbbf77fbb7f9bb37f3bb7ffbbfffbbfffbbf7dbbffdbbb7d9bb1ddbb25dfb3ddfb21dfb25dfb20ddb20dd9201dd00dddc6fddd8fddd8eddd90ddd9ecdd90c9dd2efddc6fdfeefddfceddfeeddddecdfceeddd2efffeefdf6efdf6efd966edf66ec964ec977ec837ec877ec8076c8376c8076480764001770077763b776436764337640276432774021771bf7763b77f3b777433777b376432774bbf641bf7dbbf6593b659bb6413b2593b2010320dfb201db201db20019201d920019000190000dd8019d90c9d900919009d9000190085dc000dd8eddd90c9dd0cdd9009d90c9d90081906fd900ed964ed9040c904ec9000c8040c800008076c8006480064800040006400004000040000764004640206400004000640000400037600076432764020640276400064020640000403b64003241032400020003200002000020000000192000100001000000000100000000000000019000010000100000000010000000001d900019008190000100019000010000100000000c9000080000800000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000064000040000400000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4558 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4558 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [2, 5, 6, 15, 18, 22, 26, 29]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [42, 46, 55, 62, 66, 82, 86, 102]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [106, 119, 122, 126, 130, 131, 132, 135]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [139, 142, 143, 146, 150, 153, 154, 155]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [159, 163, 166, 170, 175, 179, 183, 190]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [193, 194, 199, 203, 210, 213, 214, 215]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [219, 223, 230, 233, 234, 236, 237, 239]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [243, 250, 253, 254, 256, 257, 259, 263]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [267, 270, 273, 274, 276, 277, 278, 279]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [280, 283, 287, 290, 291, 293, 294, 295]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [296, 297, 299, 300, 303, 307, 311, 313]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [314, 316, 317, 320, 327, 331, 335, 336]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [337, 340, 347, 351, 355, 356, 357, 360]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [367, 371, 375, 378, 379, 380, 387, 391]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [395, 400, 404, 407, 411, 415, 418, 419]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [424, 427, 428, 431, 435, 438, 439, 440]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [444, 448, 451, 455, 459, 461, 462, 464]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [468, 484, 488, 495, 504, 508, 515, 524]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [528, 535, 539, 548, 552, 555, 564, 565]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [568, 572, 575, 576, 579, 588, 596, 599]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [612, 616, 632, 636, 652, 656, 663, 669]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [672, 676, 689, 692, 696, 700, 703, 709]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [712, 713, 716]
theorem t22 : g22.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22]
#print axioms ok
end SevenProof.SerialCore228
