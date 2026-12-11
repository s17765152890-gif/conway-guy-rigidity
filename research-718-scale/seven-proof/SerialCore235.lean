import MaskPilot
namespace SevenProof.SerialCore235
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 550, 581, 587, 593, 594]
def d : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000400000000040000000820c00000000000000000000000000000040000000000000000000000000000000000004000000000000000000200000000020000000410600000001000000020930000002083020041061870000000001000000000100000002083000000000000000100000000010000100208300000000800000010498000001041810020834c380000820c0801049a6dc801041871c18830c38e58000000824c000000820c0801041861c000040000400824c000400820c0821c41a61c000041060400824d36e400820c38e0c41a69f72c041061c72624d36fff6624c38e3d71e61c73cb3420041269b720041061c70620d30e39602083020971269b720871061c70638f34fb96020830e3931269b7ffb31061c71eb8f34fbffd9a930e39f5df9b7ffffdf79b71efafdcf39e59e79c98934dbffd98830e38f5c79a7dcf2dd41871c9affcdbffd98e3cc38f5c79e7dffecd41871cfaefcdbffffeebcc38f7d7fe7dfffff7de6dcfbeffffefffffbe7beffd7ffff67acf3cf7d77e6dfffff75e61c7bebff3efff67baf30e7d77ffff7fff75e79e73ebff3efffffbaf30e7df7fbff7ffffdf79f73effffffbffffefbefbff7fffffffffdf7df5ffbffffffdd79a7befbfdffbffffefbcf39f5fffffdfffdd7de79cfbfdfffffdfefbcf3df7dfeffdfffff7ce79cfbffffeffdfffbefbeffdffffffffff7df7dffffffffff7fefbefbfff7fefffffbe73ce7dfffff7feff7df79e7beff7fffff7fbe73cf7d77fff7fffff5f39e7befffffbff7fbefbcb3d77ffffffbff5f7df7fffffffffdffbefbefffffbfffffef9df3df7ffffdffbfdf7ce19ebbffffef9ffaf9cf3cf5dfffdffffdd7ce19ebbcdffef9ffafbc70cf5dfffff6cfdd7de79e6bcdffffd7fefbcfbffffeffffefbe76cf7dfffff7cffd7de3867aefffffb67eebe71c30566fff7cf3c75e38678e337ffb67feb271c305769e77cb3c75e38e182337ffb65923273cf34f39e77ebef1db3df7ffffdb3f75f38e192b37ffbe59e3af1c70c119bffdb2c91938e182080d3be59e38c1c70c11c209db2c91d208182080d38e19608c1c70c104009db2c90400859a79c70cf1d78e38648cdffed9648c9c70c104069df2cb0460e386082004ed964820040c104000070cb04708206082004000648200400004000070c304100206082000000648200000034e3861823071c304100276cb2410020608200003865820801030410000003241000000020000000182080100001000000000100000000000000018208000000100000000010000000001c30c104008182080000019208000000100000000c1040000000800000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000060820000000400000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4566 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4566 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [3, 9, 51, 62, 68, 74, 80, 95]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [106, 128, 134, 135, 139, 140, 145, 146]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [150, 151, 157, 179, 190, 199, 205, 211]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [216, 217, 222, 223, 228, 234, 243, 267]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [276, 282, 283, 287, 288, 293, 294, 299]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [305, 307, 311, 327, 351, 353, 359, 360]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [364, 365, 370, 371, 376, 382, 404, 415]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [424, 430, 436, 441, 442, 444, 447, 448]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [453, 455, 459, 488, 499, 501, 507, 513]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [519, 561, 572, 578, 584, 612, 638, 644]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [645, 649, 655, 656, 661, 667, 689, 700]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [709, 715]
theorem t11 : g11.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11]
#print axioms ok
end SevenProof.SerialCore235
