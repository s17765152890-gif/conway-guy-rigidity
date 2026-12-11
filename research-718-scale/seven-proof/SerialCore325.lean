import MaskPilot
namespace SevenProof.SerialCore325
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [550, 570, 581, 587, 592, 593, 594]
def d : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000100208700000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000400825c0821c438e7c000000000000000000040000400821c000000000000000000000000000000400000000000000000000000000000000000000000000000000000000010020970208712ebff0e39f73efbe000000001000010020970208710e39f00000000000000000001000010020870000000000000000000000000000000000000000000000000000400821c4baffc38f7dfffffcfbfffdf7df000400825c0821c4baffc38e7dcfbef80000000040000400825c0821c438e7c000000000000000000000000000000000000000000000000208710e3df7fffff3efffffffff7ffffefbe7208712ebff0e3df7fffff3effff7df7c0010020970208712ebff0e39f73efbe00000000000000000000000000000000000000000000010438e7dcfbffffffffdffffffffffffffdf7de538f7dfffffcfbffffffffdfffffbef9c821c4baffc38f7dfffffcfbfffdf7df0000000000000000000000000000000000000000000021c73effff7fffffffffffffffffff7fffbef3df73efffffffff7ffffffffffffff7df794e3df7fffff3efffffffff7ffffefbe70000000000000000000000000000000000000000000439f7dffffffffffffffdffffffffef9df79efbfffdfffffffffffffffffffdfffefbcf7dcfbffffffffdffffffffffffffdf7ce1000000000000000000000000000000000000000000073efbfffff7ffffffffbe7fffff7de394f7df7ffffffffffffff7ffffffffbe77de7beffff7fffffffffffffffffff7fffbe71c2000000000000000000000000000000000000000000007df7dfffef9fffffdf78e1ffae91c209cfbefffffdffffffffef9fffffdf78e53df7dffffffffffffffdffffffffef9df38e1040000000000000000000000000000000000000000000003efbe77ce387feba4708207482004001f7df7fffbe7fffff7de387feba4708273efbfffff7ffffffffbe7fffff7de38470820000000000000000000000000000000000000000000000001f38e11c2081d2080100001000000000fbef9df38e1ffae91c2081d208010007df7dfffef9fffffdf78e1ffae91c20801000000000000000000000000000000000000000000000000000070820040000400000000000000000007ce38470820748200400004000000003efbe77ce387feba470820748200400000000000000000000000000000000000000000000000000000000010000000000000000000000000000001c208010000100000000000000000001f38e11c2081d208010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000070820040000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4785 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4785 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [40, 57, 63, 68, 69, 74, 80, 84]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [85, 91, 128, 188, 194, 200, 201, 205]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [206, 207, 208, 210, 211, 212, 213, 214]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [215, 216, 217, 218, 219, 220, 221, 222]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [223, 224, 225, 226, 227, 228, 229, 230]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [231, 232, 233, 234, 235, 236, 237, 238]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [239, 240, 241, 242, 243, 244, 245, 246]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [247, 248, 249, 250, 251, 252, 253, 254]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [255, 256, 257, 258, 259, 260, 261, 262]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [263, 264, 265, 266, 267, 268, 269, 270]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [271, 272, 273, 274, 275, 276, 277, 278]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [279, 280, 281, 282, 283, 284, 286, 287]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [288, 289, 290, 291, 292, 293, 294, 295]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [296, 297, 298, 299, 300, 301, 302, 303]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [304, 305, 306, 307, 308, 309, 310, 311]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [312, 313, 314, 315, 316, 317, 318, 319]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [320, 321, 322, 323, 324, 325, 326, 327]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [328, 329, 330, 331, 332, 333, 334, 335]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [336, 337, 338, 339, 340, 341, 342, 343]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [344, 345, 346, 347, 348, 349, 350, 351]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [352, 353, 354, 355, 356, 357, 358, 359]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [360, 361, 362, 363, 364, 365, 366, 367]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [368, 369, 370, 371, 372, 373, 374, 375]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [376, 377, 378, 379, 380, 381, 382, 386]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [387, 393, 399, 422, 459, 465, 466, 490]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [496, 501, 502, 503, 507, 508, 512, 513]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [518, 524, 530, 627, 633, 634, 638, 644]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [649, 650, 655, 661, 678]
theorem t27 : g27.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27]
#print axioms ok
end SevenProof.SerialCore325
