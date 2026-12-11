import SplitBase137
namespace SevenProof.SerialCore137
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g8 : List Nat := [110, 112, 113, 115, 116, 118, 119, 121]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [124, 126, 127, 129, 130, 132, 133, 135]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [136, 138, 139, 141, 144, 146, 147, 149]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [150, 152, 153, 155, 156, 158, 159, 161]
theorem t11 : g11.all p=true := by decide
end SevenProof.SerialCore137
