import SplitBase314
namespace SevenProof.SerialCore314
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g4 : List Nat := [67, 68, 69, 70, 71, 97, 98, 99]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [100, 101, 102, 103, 104, 105, 106, 107]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [108, 109, 110, 111, 112, 113, 114, 137]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [138, 139, 140, 141, 142, 143, 144, 145]
theorem t7 : g7.all p=true := by decide
end SevenProof.SerialCore314
