import SplitBase137
namespace SevenProof.SerialCore137
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g24 : List Nat := [323, 324, 326, 329, 332, 334, 335, 337]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [338, 340, 341, 343, 344, 346, 349, 352]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [354, 355, 357, 358, 360, 361, 363, 364]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [366, 369, 372, 374, 375, 377, 378, 380]
theorem t27 : g27.all p=true := by decide
end SevenProof.SerialCore137
