import Rows
namespace SevenProof
namespace Core311
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
def k : List Nat := [510, 550, 581, 587, 590, 593, 594]
def part0 : List Nat := [11, 18, 22, 23, 26, 62, 66, 102]
theorem pass0 : part0.all (row k)=true := by decide
def part1 : List Nat := [106, 113, 126, 142, 145, 146, 148, 150]
theorem pass1 : part1.all (row k)=true := by decide
def part2 : List Nat := [151, 154, 157, 182, 185, 186, 188, 190]
theorem pass2 : part2.all (row k)=true := by decide
def part3 : List Nat := [191, 194, 197, 219, 222, 225, 226, 228]
theorem pass3 : part3.all (row k)=true := by decide
def part4 : List Nat := [230, 231, 234, 250, 256, 259, 262, 263]
theorem pass4 : part4.all (row k)=true := by decide
def part5 : List Nat := [265, 266, 268, 269, 270, 271, 272, 273]
theorem pass5 : part5.all (row k)=true := by decide
def part6 : List Nat := [274, 275, 276, 277, 278, 279, 280, 281]
theorem pass6 : part6.all (row k)=true := by decide
def part7 : List Nat := [282, 283, 284, 286, 287, 288, 289, 290]
theorem pass7 : part7.all (row k)=true := by decide
def part8 : List Nat := [291, 292, 293, 294, 295, 296, 297, 298]
theorem pass8 : part8.all (row k)=true := by decide
def part9 : List Nat := [299, 300, 301, 302, 303, 304, 305, 306]
theorem pass9 : part9.all (row k)=true := by decide
def part10 : List Nat := [307, 308, 309, 310, 311, 312, 313, 314]
theorem pass10 : part10.all (row k)=true := by decide
def part11 : List Nat := [315, 316, 317, 318, 319, 320, 321, 322]
theorem pass11 : part11.all (row k)=true := by decide
def part12 : List Nat := [324, 325, 328, 331, 353, 356, 359, 360]
theorem pass12 : part12.all (row k)=true := by decide
def part13 : List Nat := [362, 364, 365, 368, 384, 390, 393, 396]
theorem pass13 : part13.all (row k)=true := by decide
def part14 : List Nat := [397, 399, 400, 402, 404, 405, 408, 424]
theorem pass14 : part14.all (row k)=true := by decide
def part15 : List Nat := [430, 436, 437, 439, 440, 442, 443, 444]
theorem pass15 : part15.all (row k)=true := by decide
def part16 : List Nat := [445, 448, 455, 468, 484, 488, 521, 524]
theorem pass16 : part16.all (row k)=true := by decide
def part17 : List Nat := [527, 528, 532, 561, 564, 567, 568, 572]
theorem pass17 : part17.all (row k)=true := by decide
def part18 : List Nat := [576, 605, 612, 616, 652, 656, 692, 695]
theorem pass18 : part18.all (row k)=true := by decide
def part19 : List Nat := [696, 700, 707]
theorem pass19 : part19.all (row k)=true := by decide
def xs := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14 ++ part15 ++ part16 ++ part17 ++ part18 ++ part19
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  simp only [xs,List.all_append,pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,pass9,pass10,pass11,pass12,pass13,pass14,pass15,pass16,pass17,pass18,pass19,Bool.true_and]
#print axioms ok
end Core311
end SevenProof
