import SplitBase209
namespace SevenProof.SerialCore209
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g2 : List Nat := [37, 38, 39, 40, 41, 42, 43, 44]
theorem t2 : g2.all p=true := by decide
end SevenProof.SerialCore209
