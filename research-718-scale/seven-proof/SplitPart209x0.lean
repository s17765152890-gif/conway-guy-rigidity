import SplitBase209
namespace SevenProof.SerialCore209
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g0 : List Nat := [20, 22, 23, 24, 25, 26, 27, 28]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [29, 30, 31, 32, 33, 34, 35, 36]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [37, 38, 39, 40, 41, 42, 43, 44]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [45, 46, 47, 48, 49, 50, 51, 52]
theorem t3 : g3.all p=true := by decide
end SevenProof.SerialCore209
