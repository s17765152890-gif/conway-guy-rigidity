import MaskPilot
namespace SevenProof.Pilot311
open SevenProof Lower
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096
def k : List Nat := [510,550,581,587,590,593,594]
def d : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000001000000020930000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000040000000824c000000824c0001049a6dc000000000400000000040000000824c0000000000000000000000000000004000000000000000000000000000000001000000020930000002093000041269b700041269b70024d36fbf600000020930000002093000041269b70000000001000000000100000002093000000000000000000000040000000824c0001049a6dc001049a6dc00934dbefd80934dbefdc49b7dfffdd0001049a6dc001049a6dc00934dbefd8000000824c000000824c0001049a6dc0000000000000000002093000041269b70024d36fbf6024d36fbf6126df7fff7526df7ffff736fffffbf70024d36fbf6024d36fbf7126df7fff7400041269b700041269b70024d36fbf60000000000000001049a6dc00934dbefd849b7dfffd949b7dfffdd4dbffffffdcdbfffffffddfffdffefd849b7dfffdd49b7dffffdcdbffffefdc00934dbefd80934dbefd849b7dfffd90000000000000024d36fbf6126df7fff6536ffffff6536fffffbf737ffffffff77ffffffff77efff7fff7536fffffff736ffffffff77fff7ffbf6126df7fff6526df7fff6536fffffb64000000000000049b7dfffd94dbffffed94dfffffed94dfffdffefddffffffffddffffffffd9dfbffffefdcdffffffffddffffffffddfbffdfffd94dbfffffd94dbffffed94dfffdf6c90000000000000136fffffb6537fff7db2537fff7db2437efff7fff77fffffffb677ffffffb6577fff7ffbf77ffffffff77ffffffff677efffffb6537fffffb6537fff7db2437efb6592000000000000004dfffdf6c90dfbed96480dfbed964801dfbffffed9dffffdf6c95dfffdf6c90dfbffdfffddfffffffed9dffffffed95dfffdf6c94dfffdf6c90dfbed964801db2c90400000000000000037efb65920076cb24100076cb241000177fff7db2477efb6592037efb65920077efffffb677ffff7db2577fff7db2437efb6592037efb65920076cb241000064820000000000000000001db2c904000192080000019208000000dfbed964801db2c904001db2c9040005dfffdf6c91dfbed96480dfbed964801db2c904001db2c9040001920800000010000000000000000000000648200000004000000000400000000076cb24100006482000000648200000037efb65920076cb24100076cb2410000648200000064820000000400000000000000000000000000000000100000000000000000000000000000019208000000100000000010000000001db2c90400019208000001920800000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000064820000000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def f : Nat := 0x3ffffffffffffffffffffffffffffff8b7dffbffffbfffffffffbffffffffffffffffffdffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def p := packedRow f d 4723 false
theorem eqp : row k=p := by
  funext x
  rw [packed_correct, fresh_lit, show differences (718::k)=d by decide, show (718::k).sum=4723 by decide, show decide (592∈k)=false by decide]
  rfl
def g0 : List Nat := [11,18,22,23,26,62,66,102]
theorem t0 : g0.all p=true := by decide
def g1 : List Nat := [106,113,126,142,145,146,148,150]
theorem t1 : g1.all p=true := by decide
def g2 : List Nat := [151,154,157,182,185,186,188,190]
theorem t2 : g2.all p=true := by decide
def g3 : List Nat := [191,194,197,219,222,225,226,228]
theorem t3 : g3.all p=true := by decide
def g4 : List Nat := [230,231,234,250,256,259,262,263]
theorem t4 : g4.all p=true := by decide
def g5 : List Nat := [265,266,268,269,270,271,272,273]
theorem t5 : g5.all p=true := by decide
def g6 : List Nat := [274,275,276,277,278,279,280,281]
theorem t6 : g6.all p=true := by decide
def g7 : List Nat := [282,283,284,286,287,288,289,290]
theorem t7 : g7.all p=true := by decide
def g8 : List Nat := [291,292,293,294,295,296,297,298]
theorem t8 : g8.all p=true := by decide
def g9 : List Nat := [299,300,301,302,303,304,305,306]
theorem t9 : g9.all p=true := by decide
def g10 : List Nat := [307,308,309,310,311,312,313,314]
theorem t10 : g10.all p=true := by decide
def g11 : List Nat := [315,316,317,318,319,320,321,322]
theorem t11 : g11.all p=true := by decide
def g12 : List Nat := [324,325,328,331,353,356,359,360]
theorem t12 : g12.all p=true := by decide
def g13 : List Nat := [362,364,365,368,384,390,393,396]
theorem t13 : g13.all p=true := by decide
def g14 : List Nat := [397,399,400,402,404,405,408,424]
theorem t14 : g14.all p=true := by decide
def g15 : List Nat := [430,436,437,439,440,442,443,444]
theorem t15 : g15.all p=true := by decide
def g16 : List Nat := [445,448,455,468,484,488,521,524]
theorem t16 : g16.all p=true := by decide
def g17 : List Nat := [527,528,532,561,564,567,568,572]
theorem t17 : g17.all p=true := by decide
def g18 : List Nat := [576,605,612,616,652,656,692,695]
theorem t18 : g18.all p=true := by decide
def g19 : List Nat := [696,700,707]
theorem t19 : g19.all p=true := by decide
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19
theorem ok : check k=true := by
  apply check_rows (xs:=xs) (by decide)
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19]
#print axioms ok
end SevenProof.Pilot311
