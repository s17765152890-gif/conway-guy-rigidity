import SplitBase209
namespace SevenProof.SerialCore209
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g48 : List Nat := [685, 686, 687, 688, 689, 690, 691, 692]
theorem t48 : g48.all p=true := by decide
def g49 : List Nat := [693, 694, 695, 696, 698]
theorem t49 : g49.all p=true := by decide
end SevenProof.SerialCore209
