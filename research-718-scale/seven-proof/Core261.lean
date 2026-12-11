import Rows
namespace SevenProof
namespace Core261
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 581, 587, 590, 592, 594]
def part0 : List Nat := [12, 23, 34, 94, 96, 100, 105, 107]
theorem pass0 : part0.all (row k)=true := by decide
def part1 : List Nat := [111, 114, 125, 160, 171, 173, 174, 176]
theorem pass1 : part1.all (row k)=true := by decide
def part2 : List Nat := [177, 178, 179, 180, 181, 182, 183, 184]
theorem pass2 : part2.all (row k)=true := by decide
def part3 : List Nat := [185, 186, 188, 189, 191, 242, 244, 248]
theorem pass3 : part3.all (row k)=true := by decide
def part4 : List Nat := [250, 251, 253, 254, 255, 256, 257, 258]
theorem pass4 : part4.all (row k)=true := by decide
def part5 : List Nat := [259, 260, 261, 262, 263, 264, 265, 266]
theorem pass5 : part5.all (row k)=true := by decide
def part6 : List Nat := [268, 273, 308, 319, 321, 322, 324, 325]
theorem pass6 : part6.all (row k)=true := by decide
def part7 : List Nat := [326, 327, 328, 329, 330, 331, 332, 333]
theorem pass7 : part7.all (row k)=true := by decide
def part8 : List Nat := [334, 336, 337, 339, 350, 396, 398, 399]
theorem pass8 : part8.all (row k)=true := by decide
def part9 : List Nat := [401, 402, 403, 404, 405, 406, 407, 408]
theorem pass9 : part9.all (row k)=true := by decide
def part10 : List Nat := [409, 410, 411, 412, 413, 414, 416, 421]
theorem pass10 : part10.all (row k)=true := by decide
def part11 : List Nat := [445, 456, 467, 476, 487, 498, 533, 544]
theorem pass11 : part11.all (row k)=true := by decide
def part12 : List Nat := [558, 604, 606, 610, 615, 617, 621, 624]
theorem pass12 : part12.all (row k)=true := by decide
def part13 : List Nat := [681, 683, 684, 686, 687, 688, 690, 692]
theorem pass13 : part13.all (row k)=true := by decide
def part14 : List Nat := [694, 695, 697, 698, 699, 701, 706]
theorem pass14 : part14.all (row k)=true := by decide
def xs := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  simp only [xs,List.all_append,pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,pass9,pass10,pass11,pass12,pass13,pass14,Bool.true_and]
#print axioms ok
end Core261
end SevenProof
