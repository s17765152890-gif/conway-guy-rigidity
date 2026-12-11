import Rows
namespace SevenProof
namespace Core283
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def k : List Nat := [433, 550, 581, 587, 590, 593, 594]
def part0 : List Nat := [48, 51, 54, 55, 62, 65, 66, 68]
theorem pass0 : part0.all (row k)=true := by decide
def part1 : List Nat := [71, 74, 77, 80, 83, 86, 89, 95]
theorem pass1 : part1.all (row k)=true := by decide
def part2 : List Nat := [106, 179, 190, 196, 199, 202, 203, 205]
theorem pass2 : part2.all (row k)=true := by decide
def part3 : List Nat := [208, 209, 211, 212, 214, 215, 216, 217]
theorem pass3 : part3.all (row k)=true := by decide
def part4 : List Nat := [218, 219, 220, 221, 222, 223, 224, 225]
theorem pass4 : part4.all (row k)=true := by decide
def part5 : List Nat := [227, 228, 230, 231, 234, 237, 243, 307]
theorem pass5 : part5.all (row k)=true := by decide
def part6 : List Nat := [327, 347, 350, 351, 353, 356, 357, 359]
theorem pass6 : part6.all (row k)=true := by decide
def part7 : List Nat := [360, 362, 363, 364, 365, 366, 367, 368]
theorem pass7 : part7.all (row k)=true := by decide
def part8 : List Nat := [369, 370, 371, 372, 373, 375, 376, 378]
theorem pass8 : part8.all (row k)=true := by decide
def part9 : List Nat := [379, 382, 385, 391, 444, 455, 481, 484]
theorem pass9 : part9.all (row k)=true := by decide
def part10 : List Nat := [487, 488, 495, 498, 499, 501, 504, 507]
theorem pass10 : part10.all (row k)=true := by decide
def part11 : List Nat := [513, 516, 519, 522, 528, 539, 612, 629]
theorem pass11 : part11.all (row k)=true := by decide
def part12 : List Nat := [635, 636, 638, 641, 642, 644, 645, 647]
theorem pass12 : part12.all (row k)=true := by decide
def part13 : List Nat := [648, 649, 652, 653, 655, 656, 658, 660]
theorem pass13 : part13.all (row k)=true := by decide
def part14 : List Nat := [661, 664, 667, 670, 676]
theorem pass14 : part14.all (row k)=true := by decide
def xs := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  simp only [xs,List.all_append,pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,pass9,pass10,pass11,pass12,pass13,pass14,Bool.true_and]
#print axioms ok
end Core283
end SevenProof
