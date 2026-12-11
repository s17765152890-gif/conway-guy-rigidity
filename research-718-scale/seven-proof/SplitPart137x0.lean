import SplitBase137
namespace SevenProof.SerialCore137
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g0 : List Nat := [1, 2, 4, 5, 7, 9, 10, 11]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [12, 13, 15, 16, 18, 19, 21, 22]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [24, 27, 29, 30, 32, 33, 35, 36]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [38, 39, 41, 42, 44, 47, 49, 50]
theorem t3 : g3.all p=true := by decide
end SevenProof.SerialCore137
