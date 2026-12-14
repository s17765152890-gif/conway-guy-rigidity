import GapComplete
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy JungPersistence

/-- A bounded signed test of fixed weight and fixed coefficient sum. -/
def canSign (n : Nat) (w b : Int) := shortTest n (retained n+w) ((DigitTransfer.slots n:Int)+b)

set_option maxHeartbeats 10000000 in
theorem core1_x : canSign 20 285 1=false := by decide +kernel
set_option maxHeartbeats 10000000 in
theorem core1_y : canSign 20 283 (-1)=false := by decide +kernel
set_option maxHeartbeats 10000000 in
theorem core1_g : canSign 20 568 0=false := by decide +kernel

set_option maxHeartbeats 10000000 in
theorem core2_x : canSign 25 8783 1=false := by decide +kernel
set_option maxHeartbeats 10000000 in
theorem core2_y : canSign 25 8781 (-1)=false := by decide +kernel
set_option maxHeartbeats 10000000 in
theorem core2_g : canSign 25 17564 0=false := by decide +kernel

#print axioms core1_x
#print axioms core1_y
#print axioms core1_g
#print axioms core2_x
#print axioms core2_y
#print axioms core2_g
end CGGap
