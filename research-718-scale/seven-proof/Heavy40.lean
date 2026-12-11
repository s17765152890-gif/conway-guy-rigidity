import HeavyBase
namespace SevenProof
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
theorem row_40 : row heavy 40=true := by decide
#print axioms row_40
end SevenProof
