import SplitBase314
namespace SevenProof.SerialCore314
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g36 : List Nat := [564, 565, 566, 567, 568, 569, 571, 572]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [573, 574, 575, 576, 577, 578, 579, 580]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [604, 605, 606, 607, 608, 609, 610, 611]
theorem t38 : g38.all p=true := by decide
def g39 : List Nat := [612, 613, 614, 615, 616, 617, 618, 619]
theorem t39 : g39.all p=true := by decide
end SevenProof.SerialCore314
