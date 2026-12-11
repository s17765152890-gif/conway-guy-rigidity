import MaskPilot
namespace SevenProof.SerialCore191
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [285, 550, 570, 581, 592, 593, 594]
def d : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000010000100200700000000000000000000000000000010000000000000000000000000000080000801003800000000000000000000000000000080000000000000000000000040000400805c0801c03807c000000000000000000040000400801c0000000000000000020000200402e0400e01c03e000000000000000000020000200400e0000000000000000010020170201702e07f0e01f03e03e000000001000010020170200700e01f00000000000080100b8100381703f8700f81f01f0000000008000080100b8100380700f800000000000400805c0b81fcb81fc3f87f8f81f81f01f000400805c0805c0b81fc3807c0f80f800000200400e05c0fe5c0be1fc3fc7c0fc0f80f800200402e0400e05c0fe1c03e07c07c00000100200702e07f2fe5fefe1fe3fc7fc7c0fc0f907201702e07f2e07f0fe1fe3e07e07c07c00100381702f97f2ff7f0ff1fe3fe3e07e07c83900381703f8702f87f0ff1f03f03e03e000801c0b817c3f97fbff7ffff1ff1fe3fc3e47c839c1b81fc3f97fbf87f8ff1ff1f03f03e41c805c0be1fcbfdffbffff8ff9ff1fe1f03e41ce09c0be1fc3fc7c3fc7f8ff8f81f81f20e400e05f0fe1febfdffffffffff8ff0fe1f60e71ce0df0fe1fe3fdffffc7fc7f8ff0f91f20e706e07f0ff5feffffffffffc7f8ff0fa0720e704f81f0ff1fe3fe3e3fe3fc7f87c0f907382702f87f8ff1ffffffffffbfd7f87f03b073827c4f87f8ff1ff1ffffdfe3fc3f87d839c73837c3f87f8ffffffffffdfebfc3f87d038013827c0fc0f8ff8ff1fe1f1fe1fc3e81c839c13e07c3fc7fcff8ffffeffdfe9fc3e81d009c13e07e07c7fc7f8ff0feff4fe1fc0ec1ce09f13e1fe3fc7fc7ffff7feff4fe1f40e81c008003e03e07e07c7f87f0fa070fe0740e004e09f03f03e3fe3fc7f87f7fa7f4fa0740e004001f01f03f03e3fc3f87f03a7f03a07402704f81f81f1ff1fe3fc3fbfd3fa7f03a07002004000001f01f03e01c3f81d0380103a01002000f80f81f81f1fe1fc3e81d3f81d03801002000000f80f81f00e1fc0e81d0081d008010007c07c0fc0f8ff0fe1fc0e9fc0e81d00801000000000000f80700e0040e80400800008000000007c07c0f8070fe0740e0040e804008000000000007c038070020740200400004000000003e03e07c0387f03a07402074020040000000000000000038010020000200000000000000000003e01c0380103a0100200002000000000000000001c008010000100000000000000000001f00e01c0081d00801000010000000000000000000000008000000000000000000000000000000e004008000080000000000000000000000000000400000000000000000000000000000070020040000400000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4483 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4483 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [3, 4, 5, 15, 16, 17, 26, 27]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [28, 37, 38, 39, 40, 46, 47, 48]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [49, 50, 51, 57, 58, 60, 61, 62]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [63, 64, 68, 69, 73, 74, 75, 76]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [77, 79, 80, 84, 85, 86, 87, 88]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [89, 91, 97, 98, 99, 100, 109, 110]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [111, 120, 121, 122, 165, 174, 176, 185]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [186, 187, 188, 196, 197, 198, 199, 200]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [201, 205, 208, 209, 210, 211, 212, 216]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [217, 221, 222, 223, 224, 225, 227, 228]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [234, 235, 236, 238, 239, 245, 246, 247]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [248, 257, 258, 259, 268, 269, 270, 280]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [281, 282, 302, 311, 312, 313, 322, 323]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [324, 325, 333, 334, 335, 336, 342, 345]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [346, 347, 348, 349, 353, 354, 358, 359]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [360, 364, 365, 369, 370, 371, 372, 373]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [376, 382, 383, 384, 385, 393, 394, 395]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [396, 405, 406, 407, 450, 459, 461, 470]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [471, 472, 473, 481, 482, 483, 484, 490]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [492, 493, 494, 495, 496, 497, 501, 502]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [503, 504, 505, 506, 507, 508, 509, 512]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [513, 517, 518, 519, 520, 521, 523, 524]
theorem t21 : g21.all p=true := by decide
def g22 : List Nat := [530, 531, 532, 533, 534, 535, 542, 543]
theorem t22 : g22.all p=true := by decide
def g23 : List Nat := [544, 545, 546, 547, 553, 554, 555, 565]
theorem t23 : g23.all p=true := by decide
def g24 : List Nat := [566, 567, 576, 577, 578, 588, 589, 596]
theorem t24 : g24.all p=true := by decide
def g25 : List Nat := [597, 598, 607, 608, 609, 610, 618, 619]
theorem t25 : g25.all p=true := by decide
def g26 : List Nat := [620, 621, 627, 629, 630, 631, 632, 633]
theorem t26 : g26.all p=true := by decide
def g27 : List Nat := [634, 638, 639, 641, 642, 643, 644, 645]
theorem t27 : g27.all p=true := by decide
def g28 : List Nat := [649, 650, 654, 655, 656, 657, 658, 660]
theorem t28 : g28.all p=true := by decide
def g29 : List Nat := [661, 667, 668, 669, 670, 671, 672, 678]
theorem t29 : g29.all p=true := by decide
def g30 : List Nat := [679, 680, 681, 690, 691, 692, 702, 703]
theorem t30 : g30.all p=true := by decide
def g31 : List Nat := [713, 714, 715]
theorem t31 : g31.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31]
#print axioms ok
end SevenProof.SerialCore191
