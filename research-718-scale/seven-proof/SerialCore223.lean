import MaskPilot
namespace SevenProof.SerialCore223
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 550, 570, 587, 592, 593]
def d : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000100000000010000100008600000000000000000000000000000010000000000000000000000000000000000001000000000000000000080000000008000080004300000000400004000258000400025808218010c7000000000040000000004000040002180000000000000004000000000400004000218000000020000200012c000200012c0410c0096380100009602096004b7c2086024b7d0c31c018e30000100009600010000960208610431c0000100001000096000100009600086004b1c0080004b0104b0025be10430125be8658e12df18218092df4b2df096ffcb0d7436ffd8e38c01c65808258012df08218492df430c758638c00025800258012df00258012df412c7096f8c10c0496fa596f84b7fe5863a5b7fecf7c65bff2c35d2dbff6fbff0dfff6fafb63ffb7c718602cb7d2cb7d25bff2c31d6dbff638eb7c7196004b7c04b7c05bff04b7d25bff65be32dff9618e96dffb7dff96fffb7d75b7ffdbeffc37ffdbebedbfffdfffed8ffedfff7df1f6ffcb0c74b6ffdbeffdb7ffdbe3adfffedf1d6ffc32df016ffc16ffc97ffd96ffdb7fedf7fe1bffedf1d6dfffeffff6dfff6fffb6ffff7fffb63ffb7ffdf7fffbfffdf5d7dfff6fbff0dfff6f8eb6ffff7fffb7fffb7ff5bff7dbff0dfff45bff05fff65fff6dffb7dffb7fffbfffdb1ffdbff8dbfffdfffedaffedfff7dfffeffff7d75f7fffbfffdf7ffdbffadbfffdfffed8ffedffc6dfffeffff6ffdf6ffdb7ffd37ffd07fed17ffd87fedf7fed7ff6ffff6ffff7fffb6b8fb7ffd87fefb7ffdf5d7dfffeffff7dfff6ffe36ffff7fffb6fffb7ffdb7fffbfffdb5c7dbffec3ff7dbff6dffb4dfff49ffb41ffb407da61ffb5c7dbfffdae3edfff6dffbedffb6971869ffb7c7df7ffdbff8dbfffdfffedbebedfff61ffbedfff6d75f6fffb4ffdf6ffdb4b8c34ffda63ed37fed25f6907fed01f6901f690034c71f6b8e37fedb5c61a7fed25f69a5f69a030c71f6ffe36fafb7ffd87fefb7feda5d61a7fed31f79bff6d2e30d3ff690fb4d2fb49018418fb4871a417da400d2007da400d2000d200018e30d718617da490c2087da400d2080d31c018e38dffb6175869ffb487da697da480c20c7da438d30bed24061043ed20069040690000801c690030800348000400034800040000400001c610430820348000400034800040000638c01c6185f692030821f690034820348000400e3480184101a400020001a400020000200000000c200010000100000000010000000000000000c200010000100000000010000000000718400c2080d200010000d20001000010000000061000080000800000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000030800040000400000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4553 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4553 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [2, 4, 10, 27, 44, 50, 64, 67]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [79, 81, 84, 87, 104, 121, 124, 127]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [128, 129, 141, 144, 156, 157, 158, 161]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [164, 181, 198, 201, 212, 218, 221, 232]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [235, 238, 252, 254, 255, 258, 272, 274]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [275, 276, 277, 278, 289, 292, 294, 295]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [296, 298, 312, 315, 316, 317, 318, 329]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [332, 338, 349, 352, 354, 366, 369, 386]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [389, 406, 423, 426, 429, 431, 435, 436]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [437, 443, 446, 460, 463, 464, 465, 466]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [477, 483, 486, 500, 506, 508, 512, 514]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [520, 537, 554, 560, 574, 577, 589, 591]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [597, 614, 631, 634, 637, 651, 654, 668]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [671, 674, 691, 708, 711, 714, 716]
theorem t13 : g13.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13]
#print axioms ok
end SevenProof.SerialCore223
