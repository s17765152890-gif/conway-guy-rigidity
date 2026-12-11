import MaskPilot
namespace SevenProof.SerialCore170
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 510, 570, 581, 592, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000010000000000000010020070000000000000000000000000000001000000000000000000080000000000000080100380000000000000000000000000000008000400000000000000400801c00000000400801c03807c000000000400000000000000400821c000000000000200400e00000000200400e01c03e000000000200000000000000200410e200700000000100200700e01f00100200710e01f03e03e000100200700000000100208710e39f000000080100380700f80000100388700f81f01f00008010038000000008010438871cfb807c00400801c03807c0f80f801c43887dcf81f81f05f0801c03807c00400821c438e7dcfbef8000400e01c03e07c07c00821c43ee7c0fc0f82f8400e01c03e00000410e21c73ee7df7fe03e00700e01f03e07e07c17e21f73ee7ff7c1fc2f8770e01f03e03e00710e39f73effff7df7c200700f81f03f03e0bf10e39f73ffbe07e17c3b8700f81f01f0020871cfb9f7fffbffbff01f807c0f81f81f07f8bf1dfb9ffdffbffbe1fc3b87d0f81f81f05f887dcfbfffdfffffbefdc3807c0fc0f81fc5f8efdcfbfffdffdf0be1dc3e87c0fc0f82f8438e7dfffefffffdffeefc07e07e07c0fc2fc7feefdfffeffeffdf7ee1fc3e87e07c1fc2fc77ee7ff7ffffeffff7ee3f43e07e07e07e2ff77effff7ffffefbe70ee1f43f03e07e17c3b873efbfffff7fffbf77fa3f03f03f03e17e3bf7fffbfffff7ff3bf71fa1fc1f03f0be1fc3bf7dffbffbfffdfbbff1fa1f81f03f03f01fbbffdfffffbfffdf38e10fa0f81f81f0be1dc3e87dffdfffef9dfb8fd1fc0f81f81f00e1dfbefffffdfffef9df08fd07c0fc0f85f0ee1fc3effeffdffcefdc7e8ff07c0fc0f81f00fc07feffeffff7cef9c7082007c07c0f8070ee1f43f03effe77ce3847e83e07e07c0f8070021f7df7fffbe77ce3847003e03e07c038770fa1fc1f7ff3be77c23f41f03f03e07c03807003e03ff7df3be71c23841000003e01c038010fa0f81f81f3be11c20801f01f03e01c038010000fbef9df38e11c20801001f00e01c0087d07c0fc0f9df08e11c00f80f81f00e01c00801001f00ef9c708e10400800000000e0040080007c07c0f80708e00400000f80700e0040080000007ce38470820040000000070020040003e03e07c03847002004007c0380700200400000000700238410020000000000000020000000003e01c038010020000000038010020000000000001c208010000000000000010000000001f00e01c00801000000001c0080100000000000000100008000000000000000000000000000000e004008000000000000008000000000000000000400000000000000000000000000000070020040000000000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4443 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4443 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [3, 4, 5, 6, 7, 8, 15, 16]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [17, 18, 20, 26, 27, 28, 29, 33]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [37, 38, 39, 40, 44, 45, 51, 57]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [80, 97, 104, 108, 117, 119, 120, 121]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [128, 129, 130, 131, 132, 133, 140, 141]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [142, 143, 144, 145, 152, 153, 154, 155]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [156, 157, 163, 164, 165, 166, 168, 175]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [176, 177, 181, 188, 205, 228, 240, 241]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [245, 252, 256, 257, 258, 265, 267, 268]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [269, 270, 278, 279, 280, 281, 282, 288]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [289, 290, 291, 292, 293, 300, 301, 302]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [303, 305, 311, 312, 313, 314, 322, 323]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [324, 325, 329, 336, 342, 353, 365, 382]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [389, 393, 404, 405, 406, 413, 415, 416]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [417, 418, 425, 426, 427, 428, 429, 430]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [436, 437, 438, 439, 440, 441, 448, 449]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [450, 451, 452, 453, 460, 461, 462, 463]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [464, 465, 466, 473, 477, 490, 513, 530]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [536, 537, 541, 542, 543, 547, 548, 549]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [552, 553, 554, 555, 561, 563, 564, 565]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [566, 567, 573, 574, 575, 576, 577, 578]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [585, 586, 588, 589, 596, 597, 598, 599]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [601, 607, 608, 609, 610, 614, 618, 619]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [620, 621, 627, 629, 630, 631, 632, 638]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [650, 667, 673, 674, 678, 685, 689, 690]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [691, 698, 700, 701, 702, 710, 711, 712]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [713, 714, 715]
theorem t26 : g26.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26]
#print axioms ok
end SevenProof.SerialCore170
