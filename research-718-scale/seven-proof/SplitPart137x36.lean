import SplitBase137
namespace SevenProof.SerialCore137
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g36 : List Nat := [492, 494, 495, 497, 498, 500, 501, 503]
theorem t36 : g36.all p=true := by decide
def g37 : List Nat := [506, 508, 509, 511, 512, 514, 515, 517]
theorem t37 : g37.all p=true := by decide
def g38 : List Nat := [518, 520, 521, 523, 526, 528, 529, 531]
theorem t38 : g38.all p=true := by decide
def g39 : List Nat := [532, 534, 535, 537, 538, 540, 541, 543]
theorem t39 : g39.all p=true := by decide
end SevenProof.SerialCore137
