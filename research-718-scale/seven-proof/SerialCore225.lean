import MaskPilot
namespace SevenProof.SerialCore225
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 550, 570, 587, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000010000000001000010000830000000000000000000000000000001000000000000000000000000000000000000100000000000000000008000000000800008000418000000040000400024c000400024c0820c01061c000000000400000000040000400020c000000000000000400000000040000400020c000000020000200012600020001260410600930e01000093020930049b720830249b70618700c3960001000093000100009302083104187000010000100009300010000930008300498700800049810498024db90418124db834c3926dcb20c0926dc9a6dc936fd9871c1b6fdc38e58072cd0824c0126dc820c4926dc1863cc30e580024c0024c0126dc024c0126dc1261c936e590604936e4d36e49b7ecc30e4db7ee9f72cdbf669c726dbf76fff66dff76e3d70ffbf73cb34259b7269b724dbf6618f36dbf70e79f71cb34049b7049b704dbf649b724dbf74db966dfb34c3936dfbb7dfb36ffbb71cbb7fdfbffd9b7fddb9f5dbfffdfffdd3fffdffafdcf7efd9e69c9b6fddbefddb7fddb9e7dffefdc73efd966dc136fd936fd937fdd36fddb7efdf7ecdbfeedc72edfffefff6edff7effd76ffff7fff74ffff7feff7ffffffffe73ffff7ffbf67dff76f3976ffff7ffbf7ffbf7fcfbf7dfbf65dff64dbf64dff74dff76dfbf7dfbf7fffbffdba7fdfbfe5dbffdffffdd3fffdffffdfffffffff9cfffffffffdffffdfffe5dffffdffedd3fefdff2edffeffff7efdf7efdb77fd977fd937ed937fdd37efdf7ef9ff7efff7efff7fffb74e7b77fdf37efff7fffe73fffffffff7fbff7fff977fff7fffb75ffbf7fdbb7ffbfffdba71dbbfed9bf7dfbf6ddfb65dff64dfb64dfb641db34dfbe71dfbffdf3ceddff6ddfbeddfb6c9cb3cdfbf79dfaffdfffe5dfffdfffedd7ceddff6cdffefdff6e9c76effb66fdf6efdb64e1966fdb34ed977ed9276c937ed9076c9076c901669c77cf3877edb678c337ed9276cb276cd21669e77eff875e3b77fdb37ffb77edb271cb37ed9a77cbbf6d938619bf6c93b6593b6490304d3b649c3241db24019201db24019200192000d38619e30c1db24918209db2401920859a700d38e1dfb6c1c70cdfb649db2c9db24818269db24e1960ed9240c104ed9200c9040c900008070c900608006480004000648000400004000070c104608206480004000648000400034e18070c3076c920608276c90064820648000403864803041032400020003240002000020000000182000100001000000000100000000000000018200010000100000000010000000001c304018208192000100019200010000100000000c1000080000800000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000060800040000400000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4555 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4555 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [2, 3, 42, 62, 79, 80, 82, 86]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [106, 119, 122, 126, 128, 129, 139, 146]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [156, 157, 159, 163, 166, 179, 196, 203]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [210, 216, 223, 230, 233, 236, 240, 250]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [253, 254, 256, 260, 270, 273, 274, 276]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [277, 280, 287, 290, 293, 294, 296, 297]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [300, 310, 314, 316, 317, 320, 327, 334]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [340, 347, 353, 354, 364, 371, 384, 391]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [404, 421, 424, 428, 430, 431, 435, 436]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [441, 444, 448, 458, 464, 465, 468, 475]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [488, 507, 508, 512, 513, 552, 561, 572]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [589, 596, 612, 629, 632, 636, 638, 649]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [656, 666, 669, 673, 676, 689, 706, 709]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [713, 715, 716]
theorem t13 : g13.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13]
#print axioms ok
end SevenProof.SerialCore225
