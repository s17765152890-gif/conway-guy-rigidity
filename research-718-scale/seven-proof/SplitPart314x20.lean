import SplitBase314
namespace SevenProof.SerialCore314
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g20 : List Nat := [306, 307, 308, 309, 310, 311, 312, 313]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [314, 315, 316, 317, 318, 319, 320, 321]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [322, 323, 324, 325, 326, 327, 328, 329]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [330, 331, 353, 354, 355, 356, 357, 358]
theorem t23 : g23.all p=true := by decide
end SevenProof.SerialCore314
