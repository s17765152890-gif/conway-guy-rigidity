import Verifier
namespace SevenProof
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
def sparseCore : List Nat := [433,510,550,581,587,592,594]
theorem sparse_checked : check sparseCore=true := by decide
#print axioms sparse_checked
end SevenProof
