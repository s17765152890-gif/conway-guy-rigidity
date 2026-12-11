import SplitBase314
namespace SevenProof.SerialCore314
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g0 : List Nat := [11, 12, 13, 14, 15, 16, 17, 18]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [19, 20, 21, 22, 23, 24, 25, 26]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [27, 28, 29, 54, 55, 56, 57, 58]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [59, 60, 61, 62, 63, 64, 65, 66]
theorem t3 : g3.all p=true := by decide
end SevenProof.SerialCore314
