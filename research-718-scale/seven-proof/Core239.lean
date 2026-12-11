import Rows
namespace SevenProof
namespace Core239
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 550, 581, 592, 593, 594]
def part0 : List Nat := [57, 68, 100, 111, 134, 140, 141, 142]
theorem pass0 : part0.all (row k)=true := by decide
def part1 : List Nat := [143, 144, 145, 151, 174, 185, 205, 217]
theorem pass1 : part1.all (row k)=true := by decide
def part2 : List Nat := [228, 248, 260, 261, 282, 288, 289, 290]
theorem pass2 : part2.all (row k)=true := by decide
def part3 : List Nat := [291, 292, 293, 300, 301, 302, 303, 304]
theorem pass3 : part3.all (row k)=true := by decide
def part4 : List Nat := [305, 322, 333, 345, 365, 376, 408, 409]
theorem pass4 : part4.all (row k)=true := by decide
def part5 : List Nat := [430, 439, 441, 442, 448, 449, 450, 451]
theorem pass5 : part5.all (row k)=true := by decide
def part6 : List Nat := [452, 453, 470, 482, 493, 567, 578, 607]
theorem pass6 : part6.all (row k)=true := by decide
def part7 : List Nat := [618, 650, 661, 693, 694, 715]
theorem pass7 : part7.all (row k)=true := by decide
def xs := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  simp only [xs,List.all_append,pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,Bool.true_and]
#print axioms ok
end Core239
end SevenProof
