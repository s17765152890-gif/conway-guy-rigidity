import SplitBase137
namespace SevenProof.SerialCore137
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g40 : List Nat := [545, 546, 548, 549, 551, 552, 554, 555]
theorem t40 : g40.all p=true := by decide
def g41 : List Nat := [557, 558, 559, 560, 561, 563, 565, 566]
theorem t41 : g41.all p=true := by decide
def g42 : List Nat := [568, 569, 571, 572, 574, 575, 577, 579]
theorem t42 : g42.all p=true := by decide
def g43 : List Nat := [580, 582, 583, 585, 586, 588, 589, 591]
theorem t43 : g43.all p=true := by decide
end SevenProof.SerialCore137
