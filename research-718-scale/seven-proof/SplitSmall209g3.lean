import SplitBase209
namespace SevenProof.SerialCore209
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g3 : List Nat := [45, 46, 47, 48, 49, 50, 51, 52]
theorem t3 : g3.all p=true := by decide
end SevenProof.SerialCore209
