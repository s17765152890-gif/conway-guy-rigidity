import SplitBase137
namespace SevenProof.SerialCore137
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g12 : List Nat := [164, 166, 167, 169, 170, 172, 173, 175]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [176, 178, 181, 184, 186, 187, 189, 190]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [192, 193, 195, 196, 198, 201, 204, 206]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [207, 209, 210, 212, 213, 215, 216, 218]
theorem t15 : g15.all p=true := by decide
end SevenProof.SerialCore137
