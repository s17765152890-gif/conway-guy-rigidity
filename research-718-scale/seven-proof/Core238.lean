import Rows
namespace SevenProof
namespace Core238
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 550, 581, 590, 593, 594]
def part0 : List Nat := [6, 15, 18, 22, 26, 29, 55, 62]
theorem pass0 : part0.all (row k)=true := by decide
def part1 : List Nat := [66, 102, 106, 119, 122, 131, 132, 135]
theorem pass1 : part1.all (row k)=true := by decide
def part2 : List Nat := [139, 142, 143, 146, 150, 153, 154, 163]
theorem pass2 : part2.all (row k)=true := by decide
def part3 : List Nat := [166, 179, 183, 203, 219, 223, 230, 263]
theorem pass3 : part3.all (row k)=true := by decide
def part4 : List Nat := [267, 270, 279, 280, 283, 287, 290, 291]
theorem pass4 : part4.all (row k)=true := by decide
def part5 : List Nat := [302, 303, 307, 311, 314, 327, 331, 347]
theorem pass5 : part5.all (row k)=true := by decide
def part6 : List Nat := [367, 371, 387, 391, 404, 407, 411, 415]
theorem pass6 : part6.all (row k)=true := by decide
def part7 : List Nat := [418, 427, 428, 431, 439, 440, 444, 448]
theorem pass7 : part7.all (row k)=true := by decide
def part8 : List Nat := [450, 451, 455, 459, 462, 484, 488, 495]
theorem pass8 : part8.all (row k)=true := by decide
def part9 : List Nat := [524, 528, 532, 535, 539, 552, 564, 565]
theorem pass9 : part9.all (row k)=true := by decide
def part10 : List Nat := [568, 572, 575, 576, 579, 596, 599, 612]
theorem pass10 : part10.all (row k)=true := by decide
def part11 : List Nat := [616, 652, 656, 663, 689, 692, 696, 700]
theorem pass11 : part11.all (row k)=true := by decide
def part12 : List Nat := [703, 712, 713, 716]
theorem pass12 : part12.all (row k)=true := by decide
def xs := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  simp only [xs,List.all_append,pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,pass9,pass10,pass11,pass12,Bool.true_and]
#print axioms ok
end Core238
end SevenProof
