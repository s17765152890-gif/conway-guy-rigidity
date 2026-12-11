import SplitBase209
namespace SevenProof.SerialCore209
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g16 : List Nat := [237, 238, 239, 240, 241, 242, 243, 244]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [245, 246, 247, 248, 249, 250, 251, 252]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [253, 254, 255, 256, 257, 258, 259, 260]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [261, 262, 263, 265, 325, 327, 328, 329]
theorem t19 : g19.all p=true := by decide
end SevenProof.SerialCore209
