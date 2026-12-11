import MaskPilot
namespace SevenProof.SerialCore227
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 550, 570, 590, 592, 594]
def d : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000100000000010000100001500000000000000000000000000000010000000000000000000000000000000000001000000000000000000080000000008000080004a8000000040000400005400040000540805400055400000000040000000004000040000540000000000000004000000000400004000254000000020000200002a000200012a0412a0017aa010000150201500015520150201552a15500055400010000150001000015020151001550000100001000015000100009500095000bd50080000a8100a8004aa904a8105ea955ea8057ea054080554a855480555a8554a8555ea955000554080540005548054480554a855540155000054000540025540254002f5402f5402bf502a0402aa552aa417aad57aa557faf55fa8157ea1552a1556ab556a1557aa557aa555fa9550201552a155201556a1557a1557aa555501550001550095500bd540bd500bfd50afd40abf50aa954aab55eab55febd57ebd57fafd5fa8555ea955aad55eab55ea955febd57ea555fa8554a8555aad55e8555ea955fe9557ea5555005540255502f5502ff542ff542bfd56afd42aaf54aad57aaf55faf55feff57ebf57fafd57aa557aad57aad57faf55faf55febf57ea1557aa556ab557aad57fa557fa955fe9557ea1555015540bd550bfd50aff552ff55abfd56abd52abd54abd57ebfd5fafd5feff55ebf55eabd56ab55eabd57ebd57fbfd5fafd5febf55ea955eaa55eab55fead57fa557fa855fe8555e81554055542bf554bfd54aff552ff55aaf556ab552af5542bf57ebfd57afd57aff55aaf55aaf552af55faff57ebf57fbfd57afd57aaf55aa957aaa15fab55fea157fa157fa0557a0555201550055552bf554bfd54abd550bd55aad550a9550afd552bf55ebfd54abd56abd55aad54abd550afd5faff55ebf55ebfd56abd56aa954aa857ea815fa855fe8055e8155e8055480554000554055552af5542f5542b554025542a554020554afd552af552af5542b556ab5542a5542bf540afd57aff552af55aaf412aa552aa0102a057ea0157a0157a00152015520015000150000554015550a955009150095500015008155000554abd550a9550ad55009550a9550081502bf500abd54abd040a904aa9000a8040a800008055e800548005480004000540000400004000055400454020540000400054000040001550005542a554020540255400054020540000402af4002a4102a400020002a000020000200000001520001000010000000001000000000000000150000100001000000000100000000015500015008150000100015000010000100000000a9000080000800000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000054000040000400000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4557 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4557 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [1, 3, 6, 8, 10, 12, 17, 19]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [21, 23, 28, 30, 32, 34, 41, 43]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [48, 50, 52, 54, 63, 72, 74, 76]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [83, 85, 92, 94, 96, 105, 107, 114]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [116, 118, 120, 125, 127, 129, 131, 132]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [134, 136, 138, 140, 145, 147, 149, 151]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [153, 154, 156, 158, 160, 165, 167, 169]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [171, 174, 176, 178, 180, 189, 191, 193]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [196, 198, 200, 202, 211, 213, 214, 216]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [218, 220, 222, 231, 233, 235, 236, 237]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [238, 240, 242, 244, 253, 255, 256, 257]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [258, 260, 262, 264, 266, 268, 273, 275]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [276, 277, 278, 279, 280, 282, 284, 286]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [288, 290, 292, 293, 294, 295, 296, 297]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [298, 300, 302, 304, 306, 308, 310, 312]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [313, 314, 315, 317, 319, 326, 328, 330]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [332, 334, 336, 337, 339, 348, 350, 352]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [354, 356, 357, 359, 361, 370, 372, 374]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [376, 378, 379, 381, 390, 392, 394, 396]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [399, 401, 403, 405, 410, 412, 414, 416]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [418, 421, 423, 425, 427, 430, 432, 434]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [436, 438, 439, 441, 443, 445, 450, 452]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [454, 456, 458, 460, 461, 462, 463, 465]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [467, 474, 476, 478, 485, 487, 496, 498]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [500, 502, 507, 509, 516, 518, 520, 522]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [527, 529, 538, 540, 542, 544, 547, 549]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [551, 553, 558, 560, 562, 564, 567, 569]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [571, 573, 578, 580, 582, 584, 586, 589]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [591, 598, 600, 602, 604, 611, 613, 622]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [624, 626, 633, 635, 642, 644, 646, 655]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [664, 666, 668, 670, 675, 677, 684, 686]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [688, 690, 695, 697, 699, 701, 706, 708]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [710, 712, 715, 717]
theorem t32 : g32.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32]
#print axioms ok
end SevenProof.SerialCore227
