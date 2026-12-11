import SplitBase137
namespace SevenProof.SerialCore137
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def g44 : List Nat := [597, 599, 600, 602, 603, 605, 606, 608]
theorem t44 : g44.all p=true := by decide
def g45 : List Nat := [609, 611, 614, 617, 619, 620, 622, 623]
theorem t45 : g45.all p=true := by decide
def g46 : List Nat := [625, 626, 628, 629, 631, 634, 637, 639]
theorem t46 : g46.all p=true := by decide
def g47 : List Nat := [640, 642, 643, 645, 646, 648, 649, 651]
theorem t47 : g47.all p=true := by decide
end SevenProof.SerialCore137
