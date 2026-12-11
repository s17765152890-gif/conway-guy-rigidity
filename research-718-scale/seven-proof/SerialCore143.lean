import MaskPilot
namespace SevenProof.SerialCore143
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 570, 590, 592, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000010000000001000010000150000000000000000000000000000001000000000000000000080000000008000080000a8000000000000000000000000000000800040000000004000040000540004000054000540005540000000004000000000400004000254000000020000200002a000200002a0402a0002aa000000000200000000020001200012a00150001000015000150001550015020155001550005540001000015000100009500095000bd50080000a8100a8000aa900a8100aa950aa8002aa000080000a800480004a8005e8005ea805540054080554005548055580554a855540155000554000540025540254002f5402f5402bf502a0402aa542aa402aad42aa542aaf54aa8002aa0002a0012aa017a0017aa017fa015fa8155601552a155601556a1557a1557aa555501550001550095500bd540bd500bfd50afd40abf50aa950aab55aab50aabd52abd52aafd4aa8000aa804aa805eaa05fe805fea857fa055fa8555e8555aad55e8555ea955fe9557ea5555005540255502f5502ff542ff542bfd56afd42aaf54aad56aaf55aaf54aaff52abf52aafd42aa012aa817aa817faa15fea15feab57fa1557aa557ab557aad57fa557fa955fe9557ea1555015540bd550bfd50aff552ff55abfd56abd52abd54abd56abfd5abfd4aaff50abf50aabd02aa05eaa857ea857faa95fead5feab55ea955eaa55eab55fead57fa557fa855fe8555e81554055542bf554bfd54aff552ff55aaf556af552af5542ff56abfd42bfd42aff40aaf40aaa402aa15faaa57eaa57faa957aad57aab55aa957aaa15fab55fea157fa157fa0557a0555201550055552bf554bfd54abd550bd55aad550bd550afd502ff50abfd00bfd02abd00aa900aa8000aa95faaa55eaa55eaa856aad56aa854aa857ea815fa855fe8055e8155e8055480554000554055552af5542f5542b554035542a554035540afd402ff402af4002f402aa4002a0002aa000aa957aaa152aa15aaa012aa152aa0102a057ea0157a0157a00152015520015000155000554015550a95500d550095500155008150015500abd000bd000a900009000a8000080002aa000aa854aa8040a804aa8000a8040a800008055e800548005480004000540000400015500055400554020540055400054000540000400054002a400024000200000000020000000002aa0002a0102a000020002a000020000200000001520001000010000000001000000000155000150001500001000150000100001000000000100008000000000000000000000000000000a800008000080000000008000000000000000000400000000000000000000000000000054000040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4409 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4409 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [1, 3, 5, 6, 7, 8, 9, 10]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [12, 17, 19, 21, 23, 25, 27, 28]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [29, 30, 32, 34, 41, 43, 45, 47]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [48, 49, 50, 52, 54, 63, 65, 67]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [69, 71, 72, 74, 76, 85, 87, 89]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [92, 94, 96, 105, 107, 109, 111, 114]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [116, 118, 120, 125, 127, 129, 131, 132]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [134, 136, 138, 140, 145, 147, 149, 151]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [153, 154, 156, 158, 160, 165, 167, 169]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [171, 174, 176, 178, 180, 189, 191, 193]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [196, 198, 200, 202, 211, 213, 214, 216]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [218, 220, 222, 231, 233, 235, 236, 237]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [238, 240, 242, 244, 253, 255, 256, 257]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [258, 260, 262, 264, 266, 268, 273, 275]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [276, 277, 278, 279, 280, 282, 284, 286]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [288, 290, 292, 293, 294, 295, 296, 297]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [298, 300, 302, 304, 306, 308, 310, 312]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [313, 314, 315, 317, 319, 326, 328, 330]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [332, 334, 336, 337, 339, 348, 350, 352]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [354, 356, 357, 359, 361, 370, 372, 374]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [376, 378, 379, 381, 390, 392, 394, 396]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [399, 401, 403, 405, 410, 412, 414, 416]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [418, 421, 423, 425, 430, 432, 434, 436]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [438, 439, 441, 443, 445, 450, 452, 454]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [456, 458, 460, 461, 462, 463, 465, 474]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [476, 478, 481, 483, 485, 487, 496, 498]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [500, 501, 502, 503, 505, 507, 516, 518]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [520, 521, 522, 523, 525, 527, 529, 538]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [540, 541, 542, 543, 544, 545, 547, 549]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [551, 553, 558, 560, 561, 562, 563, 564]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [565, 567, 569, 571, 573, 575, 577, 578]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [580, 582, 583, 584, 585, 586, 589, 591]
theorem t31 : g31.all p=true := by decide
def g32 : List Nat := [595, 597, 598, 599, 600, 602, 604, 611]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [613, 615, 617, 619, 621, 622, 624, 626]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [633, 635, 637, 639, 641, 642, 644, 646]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [655, 657, 659, 661, 663, 664, 666, 668]
theorem t35 : g35.all p=true := by decide
def g36 : List Nat := [670, 675, 677, 679, 681, 684, 686, 688]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [690, 695, 697, 699, 701, 703, 706, 708]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [710, 712, 715, 717]
theorem t38 : g38.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38]
#print axioms ok
end SevenProof.SerialCore143
