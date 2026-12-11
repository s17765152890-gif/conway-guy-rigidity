import SplitBase137
namespace SevenProof.SerialCore137
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g16 : List Nat := [221, 224, 226, 227, 229, 230, 232, 233]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [235, 236, 238, 241, 243, 244, 246, 247]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [249, 250, 252, 253, 255, 256, 258, 261]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [263, 264, 266, 267, 269, 270, 272, 273]
theorem t19 : g19.all p=true := by decide
end SevenProof.SerialCore137
