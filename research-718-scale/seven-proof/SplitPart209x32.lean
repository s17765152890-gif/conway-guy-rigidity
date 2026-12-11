import SplitBase209
namespace SevenProof.SerialCore209
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g32 : List Nat := [515, 516, 517, 518, 519, 520, 521, 522]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [523, 524, 525, 526, 527, 528, 529, 530]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [531, 532, 533, 534, 535, 536, 537, 538]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [539, 540, 541, 542, 543, 544, 545, 546]
theorem t35 : g35.all p=true := by decide
end SevenProof.SerialCore209
