import SplitBase209
namespace SevenProof.SerialCore209
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g20 : List Nat := [330, 331, 332, 333, 334, 335, 336, 337]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [338, 339, 340, 341, 342, 343, 344, 345]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [346, 347, 348, 349, 350, 351, 352, 353]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [354, 355, 356, 357, 358, 359, 360, 361]
theorem t23 : g23.all p=true := by decide
end SevenProof.SerialCore209
