import MaskPilot
namespace SevenProof.Pilot239
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433,510,550,581,592,593,594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000010000000001000000020070000000000000000000000000000001000000000000000000000000000000000000100000000000000000008000000000800000010438000000040000000805c000000801c0801003807c000000000400000000040000000801c000000000000000400000000040000400821c000000020000000402e000000410e0400821d73e000020070200402e07f200400e05f0e01c03e03e000000201700000020070200410e01f000010000100201700010020870200710eb9f000010038100201743f90020871ef8710eb9ffdf01003817cb81703f97fb81702f87fcf81f01f01f080100b81fc801043817c38875cf80f80801c0805c0ba1fc801c438f7c3887dcffef80801c0be5c0ba1ffbfdc438f7dffe7dcffeffef85c0be5fefe5fcbfdfffe1fc3fe7ff7c0f80f85f2e05d0fe5fee21c7be1ff3ee7ff7c07c0e05f2e07f0ffdfee21f73efff3ee7ff7ff7c0e05f2ff7f0ffdffffff73effffffbff7ff7fff97f2ff7ffff7fefffffff9ff3ffbffbe07c2f97fbf87feff7fffb9f7ff9ffdffbffbe07c0f97fbf87fcffffffb9ffdffffdffbffbfffc0f97fbffffcfffffffeffdfffffffdffbffffffdffbfffffffffffffffffeffdffdfffe07cbfdffffe7fffffff7feffffeffeffdfffe07e07dffffe7ff7ffff7feffeffffeffdfffffbe07dfffffbff7fffffff7feffffffffffffffffffffffffffffbff7fffffff7fefffffdf03efffffdffbffffbffbff7ffff7ff3ffffdf03f03fffdffbffbffffbff7fffffff3ffffdfe9f03fffdffdffbfffffffffffffffffeffdffffffeffdfffffffdffbfffffff9ffffeff4f81fffeffeffdffffdffceffffff9ff0feff4f81f03effeffdffcfff7ceffff7fbff0feff4fa1f03effeffe7fcfffffffbff7ffff7fa7f4ffff7ff7feffffffbe77fffffdff87f7fa7d0381f7ff7ff3be7ffbe77c23bfdff87f03a7d0381f01f7ff3be7fc3ef1c23bfd3f85d03a7d0f80f81f7ff3fe1fc3fffdfe9fd3fbfd3e81d0fbffbff9df3ffdf78e11dfeffc2e81d3e81c0080fbff9df08e1f78e11c009fc2e81d0081c0080f80f9d708e1f40e104009fc0e8040087c07c07c0f9ff0fa0740eff4fe0740e9f40e00407dffceb8470fbc7082004fe174020040e00400007ceb8470020708200400074020040000400007c038410020700200000074020000003e03e01c0387d038010027f03a010020700200003e75c20801038410000003a010000000200000001c208010000100000000010000000000000001c008000000100000000010000000001f00e0040081c008000001d008000000100000000e1040000000800000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000070020000000400000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4571 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4571 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [57,68,100,111,134,140,141,142]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [143,144,145,151,174,185,205,217]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [228,248,260,261,282,288,289,290]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [291,292,293,300,301,302,303,304]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [305,322,333,345,365,376,408,409]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [430,439,441,442,448,449,450,451]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [452,453,470,482,493,567,578,607]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [618,650,661,693,694,715]
theorem t7 : g7.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7]
#print axioms ok
end SevenProof.Pilot239
