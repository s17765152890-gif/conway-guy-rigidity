import SplitBase209
namespace SevenProof.SerialCore209
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g4 : List Nat := [53, 54, 55, 56, 57, 58, 59, 60]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [61, 62, 63, 64, 65, 66, 67, 68]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [69, 70, 71, 72, 73, 74, 75, 76]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [77, 78, 79, 80, 81, 82, 83, 84]
theorem t7 : g7.all p=true := by decide
end SevenProof.SerialCore209
