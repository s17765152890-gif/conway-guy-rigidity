import MaskPilot
namespace SevenProof.SerialCore178
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 581, 587, 590, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000400000000000000400824c00000000000000000000000000000040000000000000000002000000000000000004126000000000000000000000000000000200010000000000000010020930000000000020971269b7000000000100000000000000100209300000000000000010498000000000010020934db80000000008000000000000000010498824c00000000000825c49a6dc00000801049affcdbefd8000400824c00000000000825c49a6dc000000000400824d36e00000400824c49a6df7ec000000412600000000000000824d77e69b7000002004126bff36fbf600412624d37ffff7fff6420971269b7000000004126bff36fbf600010020931269b7dfb0020971269bf36fbfffb200020934db8000000000801269bffffbefd8010498934dffffdfffdb0935df9b7dfffffffed949affcdbefd8000400934dffffdfffd90825c49a6fcdbefffed849affcdbeffdfffff6c80049a6df7ec000000412624dbfffffffff6c24d37e6df7fffffffb6da6ffffeffffffff7db6d37ffff7fff642097126dfffffffffb6526bff36fbff7ffffdb6d37ffff7fffffffbed9200936fbfffb200020934df9b7ffffffffedb69b7dffbfffffffdf6db6fffffffffdffffd96db7dfffffffed949affcdbfffffffff6db4dffffdfffffffefb6db7ffffffffeffdf6cb240026dfffff6c80049a6df7fefffffffffdb6dbeffffffff7ffff65b6dfffffffffb67feb2536ffffffff7db6d37ffff7ffffffffedb6df7fffffffbff7db2db6fffffffffdb3f6592080009bfffbed9200936fbfffffffdffffd96db7ffffdffbed9ffac94dbfffffffff6c91d2084dfffdffffd96db7dfffffffeffffecb6dbfffffffdf6cfd96486dfffffffffb648c9040000006fdf6cb240026dfffff7fefb67feb2436fffefb67ecb247482137fff7ffff659200400037efb67feb2536ffffffff7db3f75921b7fff7ffff659232410037efbffffb2c90020000000003b6592080009bfffbed9fb2c91d20801bf7db2c919208010000dfbed9ffac90400000001db2c91d2084dfffdffffd9648c90400dfbed9ffac90400800001db2cfdd648200000000000000c9040000006fdf6cb24648200400000ed9648200400000000076cb24748200000000000648200400037efb67feb2410020000076cb24748200000000000648232410000000000000000020000000003b6592080100000000000324100000000000000019208010000000000000010000000001db2c91d2080000000000192080100000000000000100008000000000000000000000000000000c904000000000000000008000000000000000000400000000000000000000000000000064820040000000000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4458 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4458 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [11, 14, 17, 18, 20, 21, 22, 23]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [24, 25, 26, 27, 28, 29, 30, 31]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [33, 34, 36, 37, 40, 42, 43, 46]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [49, 55, 66, 105, 108, 111, 114, 117]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [120, 126, 159, 179, 182, 183, 185, 188]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [191, 194, 197, 236, 239, 242, 243, 254]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [256, 259, 260, 262, 263, 265, 267, 268]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [271, 274, 307, 313, 316, 319, 322, 325]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [327, 328, 331, 351, 390, 393, 396, 399]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [402, 405, 411, 444, 455, 461, 464, 467]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [468, 470, 473, 476, 479, 482, 521, 524]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [527, 528, 535, 538, 539, 541, 544, 545]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [547, 548, 551, 552, 553, 554, 556, 557]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [558, 559, 560, 561, 562, 563, 564, 565]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [566, 567, 568, 569, 572, 573, 576, 598]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [601, 604, 605, 607, 608, 610, 611, 612]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [613, 614, 615, 616, 617, 618, 620, 621]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [623, 624, 627, 630, 636, 669, 689, 692]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [693, 695, 698, 701, 704, 707]
theorem t18 : g18.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18]
#print axioms ok
end SevenProof.SerialCore178
