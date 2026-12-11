import SplitBase209
namespace SevenProof.SerialCore209
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g0 : List Nat := [20, 22, 23, 24, 25, 26, 27, 28]
theorem px20 : p 20=true := by decide
theorem px22 : p 22=true := by decide
theorem px23 : p 23=true := by decide
theorem px24 : p 24=true := by decide
theorem px25 : p 25=true := by decide
theorem px26 : p 26=true := by decide
theorem px27 : p 27=true := by decide
theorem px28 : p 28=true := by decide
theorem t0 : g0.all p=true := by simp only [g0,List.all_cons,List.all_nil,Bool.true_and,px20,px22,px23,px24,px25,px26,px27,px28]
end SevenProof.SerialCore209
