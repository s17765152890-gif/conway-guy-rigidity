import SplitBase209
namespace SevenProof.SerialCore209
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g1 : List Nat := [29, 30, 31, 32, 33, 34, 35, 36]
theorem t1 : g1.all p=true := by decide
end SevenProof.SerialCore209
