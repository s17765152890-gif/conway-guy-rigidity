import SplitBase314
namespace SevenProof.SerialCore314
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g16 : List Nat := [273, 274, 275, 276, 277, 278, 279, 280]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [281, 282, 283, 284, 286, 287, 288, 289]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [290, 291, 292, 293, 294, 295, 296, 297]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [298, 299, 300, 301, 302, 303, 304, 305]
theorem t19 : g19.all p=true := by decide
end SevenProof.SerialCore314
