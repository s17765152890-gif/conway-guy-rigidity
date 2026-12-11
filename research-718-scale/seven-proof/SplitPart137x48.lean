import SplitBase137
namespace SevenProof.SerialCore137
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g48 : List Nat := [654, 657, 659, 660, 662, 663, 665, 666]
theorem t48 : g48.all p=true := by decide
def g49 : List Nat := [668, 669, 671, 674, 676, 677, 679, 680]
theorem t49 : g49.all p=true := by decide
def g50 : List Nat := [682, 683, 685, 686, 688, 689, 691, 694]
theorem t50 : g50.all p=true := by decide
def g51 : List Nat := [696, 697, 699, 700, 702, 703, 705, 706]
theorem t51 : g51.all p=true := by decide
end SevenProof.SerialCore137
