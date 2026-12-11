import SplitBase137
namespace SevenProof.SerialCore137
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g52 : List Nat := [708, 709, 711, 714, 716, 717]
theorem t52 : g52.all p=true := by decide
end SevenProof.SerialCore137
