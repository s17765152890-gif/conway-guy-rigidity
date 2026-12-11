import SplitBase137
namespace SevenProof.SerialCore137
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g28 : List Nat := [381, 383, 384, 386, 389, 392, 394, 395]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [397, 398, 400, 401, 403, 404, 406, 409]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [411, 412, 414, 415, 417, 418, 420, 421]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [423, 424, 426, 429, 431, 432, 434, 435]
theorem t31 : g31.all p=true := by decide
end SevenProof.SerialCore137
