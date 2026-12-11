import MaskPilot
namespace SevenProof.SerialCore139
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 550, 570, 587, 592, 593]
def d : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000100000000010000100008600000000000000000000000000000010000000000000000000800000000080000800043000000000000000000000000000000080004000000000400004000258000400025800218010c700000000004000000000400004000218000000020000200012c000200012c0410c008638000000000200000000020001200010c0096000100009600096004b7c0096024b7d0431c018e300001000096000100009600086004b1c0080004b0104b0025be10430125be8618e00c718000080004b000480004b0025b00258e12df00258092df012df096ffc92df436ffd8638c01c65800258012df00258012df412c7096f8c10c0496fa596f84b7fe5863a1b7fec71c600e32c0012c0096f8096c0096fa4b7f84b7c65bff24b7d2dbff25bff2dfff6dbff63ffb7c719600cb7c04b7c05bff04b7d25bff65be32dff9618e96dffb7dff96fffb7c75b1ffdbe38c30065be025be02dff92dfe92dffb6ffd96ffcb7ffdb6ffdbfffdb7ffdbffedfffedf1f6ffc32df016ffc16ffc97ffd96ffdb7fedf7fe5bffedf1d6dfffeffff6dfff6ffeb6f8fb7fe186380b7fe0b7fe4bffedbff6dbff6ffff4dfff6fffb6ffff7fffb7fffb7ffdbff7dbff0dfff45bff05fff65fff6dffb7dffb7fffbfffdb7ffdbff8dbfffdfffedbffedffb6dff86fffa0c7182fffb0ffdb6ffdbffedbfffdfffed8ffedfff6dfffeffff6ffdf6ffdb7ffd37ffd07fed17ffd87fedf7fedfff6ffff6ffff7fffb6fffb7ffd97fffb7fedb7fedbffe93ff683ff680e30c3ff6f8fb6bffb7ffdb7fffbfffdb5c7dbffed3ff7dbff6dffb4dfff49ffb41ffb407da61ffb7c7dbfffdbffedfff6dfffedffb6dfff69ffb4dffb6ffda4bfda4ffda03ed203ed300618e3edffc6d71f6fffb4ffdf6ffdb4b8c34ffda63ed37fed25f6907fed01f6901f698034c71f6ffe37fedb7ffda7fed27feda5f6927fed31f690ff692fb4801b480fb4801a4001a638031c71bff6c2e30d3ff690fb4d2fb49018418fb4871a417da400d2007da400d2000d31c018e30dffb617da49ffb487da407da480d2007da438d2006d200690000900069000080000c718038c30bed24061043ed20069040690000801c690030800348000400034800040000638c01c6105f692034801f6900348003480004000348018400024000200000000020000000000e3080184101a400020001a400020000200000000c200010000100000000010000000000718400c2000d200010000d20001000010000000001000080000000000000000000000000000006100008000080000000008000000000000000000400000000000000000000000000000030800040000400000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4405 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4405 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [2, 3, 4, 7, 8, 9, 10, 11]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [13, 27, 30, 31, 32, 33, 44, 47]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [50, 53, 64, 67, 81, 84, 87, 104]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [121, 124, 127, 128, 129, 141, 144, 158]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [161, 164, 181, 198, 201, 212, 218, 221]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [232, 235, 238, 252, 254, 255, 258, 272]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [274, 275, 276, 277, 278, 289, 292, 294]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [295, 296, 298, 312, 315, 316, 317, 318]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [329, 332, 338, 349, 352, 366, 369, 386]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [389, 406, 423, 426, 429, 443, 446, 460]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [463, 464, 466, 483, 486, 497, 500, 503]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [506, 517, 520, 523, 537, 539, 540, 542]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [543, 554, 557, 559, 560, 561, 562, 563]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [574, 577, 579, 580, 582, 583, 584, 585]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [589, 591, 595, 596, 597, 600, 601, 602]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [603, 614, 617, 623, 624, 625, 631, 634]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [637, 639, 651, 654, 668, 671, 674, 691]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [708, 711, 714, 716]
theorem t17 : g17.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17]
#print axioms ok
end SevenProof.SerialCore139
