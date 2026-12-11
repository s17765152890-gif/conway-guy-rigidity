import MaskPilot
namespace SevenProof.SerialCore243
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [433, 510, 550, 587, 592, 593, 594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000010000000001000000000870000000000000000000000000000001000000000000000000000000000000000000100000000000000000008000000000800000000438000000040000000025c000000021c08000010e7c000000000400000000040000000021c000000000000000400000000040000400021c000000020000000012e000000010e0400000973e0000008702000004bff200000439f0e00001cfbe000000009700000000870200010439f0000100001000097000100008700087004b9f00000043810000025ff90000021cf8700012ffdf000010e7cb800017fffb8100073efcf80001f7df08000012ffc8000410e7c38025c73ef80021c0025c012ffc021c010e7c10e7c97fef80000873e5c0000bfffdc000439f7e7c005fffef84001cfbffe4001fffffe1c007dfff7c0000fbff2e00105fffee00871cfbf3e4bff7df7c0439f04bff05fffe439f21cfbf1cfbeffff7c0000e7dfff0010ffffff00073efffbe007fffff97001f7ffff7001ffffdf9f003ffffbe00007fefff821c7fffff90e7df7ffdf7fffbeffc073ef97fff87ffff73efb9f7ffdf7dffffffc0000fbffff801cffffefc007dffffdf007ffff7ffc00fbfffffc00ffffffef801fffffe00007dffffc39f7ffff7dcfbeffffefffffdffbe07df7dffffe7ffff7df7feffffefbe7ffffbe00007dffffc01f7ffffff003effffff003fffffffe007fffffbe007ffffff7c01ffffdf00003efffff3efbffffbff7df7ffff3ffffdf7df03effdfffffbffffbef9df7ffff7ce1ffffdf00003fffffc00fbffffff801fffffef801fff7ffff007dffffdf001fbffff9c00ffffef80001ffffffdf7dfff7cefbe77ffff0ffff4fbe701ffbeffff7dfff7df384ffffff1c20fffbff00003effffe007cfdffffc0077ffff7c0074ffffff003efffbe70007fffff84007ffdf380001f7fffbef9c7ef9c27ce13fffd07fe907ce101f7df7fe93e7ef9c70803bfffd04003a7fef80001f7ffdf001c3fffffc0013ffef9c0010fbfffd001f3f7ce10001dfffe80001d3e7080000fbff49f3841f38401c201ffa401d2001c2000fbe71d200e1f384100009ffa40000087df7c0000f9fbe700040effff40000e9f38400007dffa400070f9c2000004ffd20000040e10000007ce90070800708000400074800040000400007ce10400020708000000074800000003ef9c0000387ce10000027fe90000020708000003e74800001038400000003a400000000200000001c200010000100000000010000000000000001c200000000100000000010000000001f3840000081c200000001d200000000100000000e1000000000800000000080000000000000000004000000000000000000000000000000000000400000000000000000000000000000070800000000400000000040000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4577 true
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4577 by decide, show decide (592∈k)=true by decide]
  rfl
def g0 : List Nat := [17, 18, 19, 20, 21, 22, 23, 24]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [25, 26, 51, 57, 58, 59, 60, 61]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [62, 63, 64, 65, 66, 94, 100, 101]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [102, 103, 104, 105, 106, 107, 108, 128]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [134, 135, 136, 137, 138, 139, 140, 141]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [142, 143, 144, 145, 146, 147, 148, 149]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [150, 151, 157, 178, 179, 185, 191, 211]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [222, 228, 234, 254, 255, 276, 282, 288]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [294, 295, 296, 297, 298, 299, 305, 316]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [339, 359, 365, 371, 372, 376, 382, 402]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [408, 409, 413, 414, 415, 416, 436, 442]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [443, 444, 445, 446, 447, 448, 449, 450]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [451, 452, 453, 454, 455, 456, 457, 458]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [459, 484, 485, 486, 487, 488, 489, 490]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [491, 492, 493, 499, 527, 528, 529, 530]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [531, 532, 533, 534, 535, 536, 561, 567]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [568, 569, 571, 572, 573, 574, 575, 576]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [610, 611, 612, 613, 614, 615, 616, 617]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [618, 624, 644, 650, 651, 652, 653, 654]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [655, 656, 657, 658, 659, 660, 667, 687]
theorem t19 : g19.all p=true := by decide
def g20 : List Nat := [688, 692, 693, 694, 695, 696, 697, 698]
theorem t20 : g20.all p=true := by decide
def g21 : List Nat := [699, 700, 701]
theorem t21 : g21.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21]
#print axioms ok
end SevenProof.SerialCore243
