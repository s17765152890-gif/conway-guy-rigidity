import SplitBase314
namespace SevenProof.SerialCore314
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g32 : List Nat := [486, 487, 488, 489, 490, 491, 492, 493]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [494, 495, 496, 521, 522, 523, 524, 525]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [526, 527, 528, 529, 530, 531, 532, 533]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [534, 535, 536, 537, 538, 539, 561, 563]
theorem t35 : g35.all p=true := by decide
end SevenProof.SerialCore314
