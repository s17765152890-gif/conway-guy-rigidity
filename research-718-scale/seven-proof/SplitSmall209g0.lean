import SplitBase209
namespace SevenProof.SerialCore209
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g0 : List Nat := [20, 22, 23, 24, 25, 26, 27, 28]
theorem t0 : g0.all p=true := by decide
end SevenProof.SerialCore209
