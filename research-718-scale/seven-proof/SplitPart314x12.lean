import SplitBase314
namespace SevenProof.SerialCore314
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g12 : List Nat := [221, 222, 223, 224, 225, 226, 227, 228]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [229, 230, 231, 232, 233, 234, 235, 236]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [237, 238, 239, 259, 261, 262, 263, 264]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [265, 266, 267, 268, 269, 270, 271, 272]
theorem t15 : g15.all p=true := by decide
end SevenProof.SerialCore314
