import SplitBase314
namespace SevenProof.SerialCore314
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g44 : List Nat := [701, 702, 703, 704, 705, 706, 707]
theorem t44 : g44.all p=true := by decide
end SevenProof.SerialCore314
