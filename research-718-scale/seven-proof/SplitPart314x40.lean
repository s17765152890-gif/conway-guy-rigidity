import SplitBase314
namespace SevenProof.SerialCore314
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g40 : List Nat := [620, 621, 647, 648, 649, 650, 651, 652]
theorem t40 : g40.all p=true := by decide
def g41 : List Nat := [653, 654, 655, 656, 657, 658, 659, 660]
theorem t41 : g41.all p=true := by decide
def g42 : List Nat := [661, 662, 663, 664, 689, 690, 691, 692]
theorem t42 : g42.all p=true := by decide
def g43 : List Nat := [693, 694, 695, 696, 697, 698, 699, 700]
theorem t43 : g43.all p=true := by decide
end SevenProof.SerialCore314
