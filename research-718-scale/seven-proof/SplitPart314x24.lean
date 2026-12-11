import SplitBase314
namespace SevenProof.SerialCore314
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g24 : List Nat := [359, 360, 361, 362, 363, 364, 365, 366]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [367, 368, 369, 370, 371, 372, 373, 393]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [395, 396, 397, 398, 399, 400, 401, 402]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [403, 404, 405, 406, 407, 408, 409, 410]
theorem t27 : g27.all p=true := by decide
end SevenProof.SerialCore314
