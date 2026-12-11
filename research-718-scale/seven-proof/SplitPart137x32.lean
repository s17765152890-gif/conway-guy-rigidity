import SplitBase137
namespace SevenProof.SerialCore137
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g32 : List Nat := [437, 438, 440, 441, 443, 444, 446, 449]
theorem t32 : g32.all p=true := by decide
def g33 : List Nat := [451, 452, 454, 455, 457, 458, 460, 461]
theorem t33 : g33.all p=true := by decide
def g34 : List Nat := [463, 466, 468, 469, 471, 472, 474, 475]
theorem t34 : g34.all p=true := by decide
def g35 : List Nat := [477, 478, 480, 481, 483, 486, 489, 491]
theorem t35 : g35.all p=true := by decide
end SevenProof.SerialCore137
