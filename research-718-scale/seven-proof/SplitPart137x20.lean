import SplitBase137
namespace SevenProof.SerialCore137
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g20 : List Nat := [274, 275, 276, 278, 280, 281, 283, 284]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [286, 287, 289, 290, 292, 294, 295, 296]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [297, 298, 300, 301, 303, 304, 306, 307]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [309, 312, 314, 315, 317, 318, 320, 321]
theorem t23 : g23.all p=true := by decide
end SevenProof.SerialCore137
