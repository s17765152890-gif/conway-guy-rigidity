import SplitTrace137
import SplitPart137x0
import SplitPart137x4
import SplitPart137x8
import SplitPart137x12
import SplitPart137x16
import SplitPart137x20
import SplitPart137x24
import SplitPart137x28
import SplitPart137x32
import SplitPart137x36
import SplitPart137x40
import SplitPart137x44
import SplitPart137x48
import SplitPart137x52
namespace SevenProof.SerialCore137
set_option maxRecDepth 20000
def xs := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38 ++ g39 ++ g40 ++ g41 ++ g42 ++ g43 ++ g44 ++ g45 ++ g46 ++ g47 ++ g48 ++ g49 ++ g50 ++ g51 ++ g52
theorem ok : check k=true := by
  apply check_rows (xs:=xs) trace_ok
  rw [eqp]
  simp only [xs,List.all_append,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39,t40,t41,t42,t43,t44,t45,t46,t47,t48,t49,t50,t51,t52]
#print axioms ok
end SevenProof.SerialCore137
