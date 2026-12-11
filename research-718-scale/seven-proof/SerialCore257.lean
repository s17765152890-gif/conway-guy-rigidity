import MaskPilot
namespace SevenProof.SerialCore257
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 570, 587, 590, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000010000000000000010000930000000000000000000000000000001000000000000000000000000000000000000100000000000000000008000000000000008000498000000000000400024c00000000400824c0126dc000000000400000000000000400024c000000000000000400000000000000400024c000000000000200012600000000200412600936e00000010020930049b70000020931269b704dbf600010000930000000010020931049b700000000010000930000000010000930049b700000008010498024db8000010498934db926dfb0000824c49a6dc136fd801049a6fcdbefd937fd90824c0126dc00000824c49a6fcd36fd8000400024c0126dc00400024c4126dc936fd8000412624d36e09b7ec00024d37e6df7ecdbfec841269bf36fbf64dff6624d36ffff7fff64ffb75269b704dbf60001269bf36ffff7dff6400930049b704dbf60931049bf34dbf66dff6400934df9b7dfb26ffb31049b7fffbfffb37fdba934dbeffdfffd93ffddf9b7dfffffffed94feefcdbefd937fd98024dbfffdfffffffedd0126dc136fd937fd926fcd37ffdf7fd9bfedd0126df7fefffec9ff6efcd36ffffffff6cfff77e6df7ffffffff653fffffeffffffff7fb2d37fbff7fff64dfb76e49b7ffffffffff7dbb704dbf64dff64dfb74dfff7dffffffb66fdbb704dbfffffffdb29fddfff7dffffffffd96fffdffbffffeffdfffb4dffffffffdf7ffddfca6dfffffffed9076edfb36ffffffdf7ffd976fd937fd937ed9076edf7ffffffffff6c93b76fd937fff7feff65a6ff7fffffffbfffffe537ffffffff7db3f77ff9b7fffffffb659fbb7fc9bfffbff7db2405dbfecdff7dfff659fb24dff64dfb641db2405dbfffffffdfffed9200cdff64dfbed9fbbf94dbfffffffdf6cfddffe4dfffdffbed964aedff66fffeffff6c90466ffb26fdf6cfd96480137fdb37ed967ec90464837ed9076c9006480137fdf7fffb67ecb2400037ed9076cb2576ff937fff7fffb6592337fd937efb67ecb24109bfed9bf7db3f65920001bf6c83b659232410000dfb649db2411920001001db24019200010000dfb659fb2c91920800001db240192084dff64dfbed9fb2c90400dfb641db2c9192080006fdb24ed9648c90400000ed9200c90400800000076c900648000400000000648000400000000076c904648200400000000648000400037ed9076cb2464820000076c90064820040000003b64803241002000000003240002000000000000192000100000000000000100000000000000019200010000000000000010000000001db24019208010000000019200010000000000000c9000080000000000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000064800040000000000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4595 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4595 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [11, 22, 37, 40, 42, 43, 46, 82]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [88, 102, 106, 114, 115, 117, 119, 120]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [123, 126, 159, 162, 165, 166, 168, 169]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [170, 171, 172, 176, 179, 183, 186, 193]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [196, 197, 200, 203, 230, 236, 250, 253]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [254, 256, 260, 263, 270, 273, 274, 276]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [277, 280, 290, 293, 294, 296, 297, 300]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [307, 310, 313, 314, 316, 317, 318, 319]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [320, 324, 327, 331, 334, 340, 384, 387]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [390, 391, 393, 394, 396, 397, 401, 404]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [408, 411, 418, 421, 422, 424, 425, 428]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [444, 455, 464, 467, 468, 470, 473, 475]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [476, 479, 488, 521, 547, 548, 552, 553]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [556, 598, 601, 604, 605, 612, 616, 629]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [630, 633, 636, 669, 672, 675, 676, 678]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [681, 682, 689, 693, 696, 706, 707, 709]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [710, 713]
theorem t16 : g16.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16]
#print axioms ok
end SevenProof.SerialCore257
