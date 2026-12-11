import SplitBase209
namespace SevenProof.SerialCore209
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g8 : List Nat := [85, 86, 87, 88, 89, 90, 91, 92]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [93, 94, 95, 96, 97, 98, 99, 100]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [101, 102, 103, 104, 105, 106, 108, 194]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [196, 197, 199, 200, 201, 202, 203, 204]
theorem t11 : g11.all p=true := by decide
end SevenProof.SerialCore209
