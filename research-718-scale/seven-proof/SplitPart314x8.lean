import SplitBase314
namespace SevenProof.SerialCore314
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g8 : List Nat := [146, 147, 148, 149, 150, 151, 152, 153]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [154, 155, 157, 179, 180, 181, 182, 183]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [184, 185, 186, 187, 188, 189, 190, 191]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [192, 193, 194, 195, 196, 197, 219, 220]
theorem t11 : g11.all p=true := by decide
end SevenProof.SerialCore314
