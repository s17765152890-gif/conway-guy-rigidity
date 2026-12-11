import SplitBase137
namespace SevenProof.SerialCore137
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g4 : List Nat := [52, 53, 55, 56, 58, 59, 61, 64]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [67, 69, 70, 72, 73, 75, 76, 78]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [79, 81, 84, 87, 89, 90, 92, 93]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [95, 96, 98, 99, 101, 104, 107, 109]
theorem t7 : g7.all p=true := by decide
end SevenProof.SerialCore137
