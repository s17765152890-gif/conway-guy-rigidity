import MaskPilot
namespace SevenProof.SerialCore262
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 581, 587, 590, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000400000000000000000824c00000000000000000000000000000040000000000000000000000000000000000004000000000000000000200000000000000000412600000000000000020930000000000020041269b70000000001000000000000000002093000000000000000100000000000000100209300000000000000010498000000000010020934db8000000000801049a6dc000000010498934dbefd8000000824c00000000000801049a6dc000000000400824c00000000000825c49a6dc000000000400824d36e00000000824c49a6df7ec000000412624d36fbf600400824d37e6df7fff6420041269b700000000412624d36fbf600000020971269b7000000004126bff36fbf600000020931269b7dfb0000041269bf36fbfffb210020934df9b7dfffdb0931269b7dffbffffed9498934dbefd8000020935df9b7dfffd90001049affcdbefd8000000934dffffdfffd90001049a6fcdbefffec8400934dbfffdfffff6ca4c49a6df7fefffffb6da6fcdbeffffffff7db6d37e6df7fff6400049a6ffffefffffb640024d37ffff7fff640004126dfffffffffb640024d36fbff7ffffdb293126df7ffffffffedb69bf36fbfffffffdf6db6ffff7ffffdffbedb6db7dffbffffed9000936fffffffffdf6c90049b7dfffffffed9000934dbfffffffff6c90049b7dfffffffefb6da6fcdbfffffffff7db6dbeffdfffff7fefb6db7dfffffffffb67ecb6dbeffffffff7db240126dfffffffffb659200136ffffffff7db240126df7ffffffffed9200136fffffbff7db6db6fbff7ffffdfffedb6df7fffffffbed9fb2db6fffffffffdf6c91929b7ffffdffbed9648004dbfffffffff6c9040004dfffdffffd9648004dbffffeffffecb240004dfffdf6cfd96db7dfffffffefb67ecb6dbffffeffdf6cb2464a6dfffff7fffb659200426fffefb67ecb241000137fff7ffff659200000037efb67feb241000137fff7db3f759208000037efb659232536fffffbff7db2c91921b7fff7db3f6592080109bfffbed9fb2c90400001bf7db2c919208000000dfbed9ffac90400000001db2c91d208000000dfbed9648c90400000001db2c9040084dfffdf6cfd9648200400dfbed9648c9040000006fdf6cb24648200000000ed9648200400000000076cb24748200000000000648200400000000076cb24100200000000000648200000037efb659232410000000076cb2410020000000003b65920801000000000003241000000000000000192080100000000000000100000000000000019208000000000000000010000000001db2c904008000000000019208000000000000000c9040000000000000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000064820000000000000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4606 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4606 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [11, 22, 28, 31, 34, 37, 40, 43]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [49, 88, 91, 94, 95, 102, 105, 106]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [108, 111, 114, 117, 120, 126, 159, 165]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [168, 171, 172, 174, 175, 177, 178, 179]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [180, 181, 182, 183, 184, 185, 187, 188]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [190, 191, 194, 197, 236, 239, 242, 243]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [245, 248, 249, 251, 252, 254, 255, 256]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [257, 258, 259, 260, 261, 262, 263, 264]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [265, 267, 268, 271, 274, 307, 313, 316]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [319, 320, 322, 323, 325, 326, 327, 328]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [329, 330, 331, 332, 333, 335, 336, 338]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [339, 342, 345, 351, 390, 393, 396, 397]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [399, 400, 402, 403, 404, 405, 406, 407]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [408, 409, 410, 411, 412, 413, 415, 416]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [419, 422, 444, 455, 461, 464, 467, 470]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [473, 476, 479, 482, 488, 499, 521, 538]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [541, 544, 547, 553, 559, 598, 601, 604]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [605, 612, 615, 616, 618, 621, 624, 627]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [630, 669, 675, 678, 681, 682, 684, 685]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [687, 688, 689, 692, 693, 695, 696, 698]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [700, 701, 704, 707]
theorem t20 : g20.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20]
#print axioms ok
end SevenProof.SerialCore262
