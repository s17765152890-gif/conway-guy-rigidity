import BoundRows0
import BoundRows3
import BoundRows6
import BoundRows9
import BoundRows12
import BoundRows15
import BoundRows18
import BoundRows21
import BoundRows24
import BoundRows27
import BoundRows30
import BoundRows33
import BoundRows36
import BoundRows39
import BoundRows42
import BoundRows45
import BoundRows48
import BoundRows51
import BoundRows54
import BoundRows57
import BoundRows60
import BoundRows63
import BoundRows66
import BoundRows69
import BoundRows72
import BoundRows75
namespace JungMinimum
open FixedTotal.Jung13
set_option maxRecDepth 20000
def pairs : List (Nat × Nat) := [(1120,1690),(1120,1975),(1120,2123),(1120,2200),(1120,2240),(1120,2260),(1120,2271),(1120,2277),(1120,2280),(1120,2282),(1120,2283),(1120,2284),(1690,1975),(1690,2123),(1690,2200),(1690,2240),(1690,2260),(1690,2271),(1690,2277),(1690,2280),(1690,2282),(1690,2283),(1690,2284),(1975,2123),(1975,2200),(1975,2240),(1975,2260),(1975,2271),(1975,2277),(1975,2280),(1975,2282),(1975,2283),(1975,2284),(2123,2200),(2123,2240),(2123,2260),(2123,2271),(2123,2277),(2123,2280),(2123,2282),(2123,2283),(2123,2284),(2200,2240),(2200,2260),(2200,2271),(2200,2277),(2200,2280),(2200,2282),(2200,2283),(2200,2284),(2240,2260),(2240,2271),(2240,2277),(2240,2280),(2240,2282),(2240,2283),(2240,2284),(2260,2271),(2260,2277),(2260,2280),(2260,2282),(2260,2283),(2260,2284),(2271,2277),(2271,2280),(2271,2282),(2271,2283),(2271,2284),(2277,2280),(2277,2282),(2277,2283),(2277,2284),(2280,2282),(2280,2283),(2280,2284),(2282,2283),(2282,2284),(2283,2284)]
theorem all_ok {ij : Nat × Nat} (h : ij∈pairs) : CoreOK ij.1 ij.2 := by
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact R0.ok
  · exact R1.ok
  · exact R2.ok
  · exact R3.ok
  · exact R4.ok
  · exact R5.ok
  · exact R6.ok
  · exact R7.ok
  · exact R8.ok
  · exact R9.ok
  · exact R10.ok
  · exact R11.ok
  · exact R12.ok
  · exact R13.ok
  · exact R14.ok
  · exact R15.ok
  · exact R16.ok
  · exact R17.ok
  · exact R18.ok
  · exact R19.ok
  · exact R20.ok
  · exact R21.ok
  · exact R22.ok
  · exact R23.ok
  · exact R24.ok
  · exact R25.ok
  · exact R26.ok
  · exact R27.ok
  · exact R28.ok
  · exact R29.ok
  · exact R30.ok
  · exact R31.ok
  · exact R32.ok
  · exact R33.ok
  · exact R34.ok
  · exact R35.ok
  · exact R36.ok
  · exact R37.ok
  · exact R38.ok
  · exact R39.ok
  · exact R40.ok
  · exact R41.ok
  · exact R42.ok
  · exact R43.ok
  · exact R44.ok
  · exact R45.ok
  · exact R46.ok
  · exact R47.ok
  · exact R48.ok
  · exact R49.ok
  · exact R50.ok
  · exact R51.ok
  · exact R52.ok
  · exact R53.ok
  · exact R54.ok
  · exact R55.ok
  · exact R56.ok
  · exact R57.ok
  · exact R58.ok
  · exact R59.ok
  · exact R60.ok
  · exact R61.ok
  · exact R62.ok
  · exact R63.ok
  · exact R64.ok
  · exact R65.ok
  · exact R66.ok
  · exact R67.ok
  · exact R68.ok
  · exact R69.ok
  · exact R70.ok
  · exact R71.ok
  · exact R72.ok
  · exact R73.ok
  · exact R74.ok
  · exact R75.ok
  · exact R76.ok
  · exact R77.ok
theorem coverage : (SevenProof.pick 11 seed).all (fun k => pairs.any (fun ij => decide (core ij.1 ij.2=k)))=true := by decide
theorem pairs_valid : pairs.all (fun ij => decide (ij.1∈seed ∧ ij.2∈seed ∧ ij.1<ij.2))=true := by decide
#print axioms all_ok
end JungMinimum
