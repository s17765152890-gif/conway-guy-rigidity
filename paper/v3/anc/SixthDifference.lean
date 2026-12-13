import SixthLow
namespace Sixth
open Early GapRollback JungPersistence JungEntry ConwayGuy

theorem difference_only {n : Nat} (lo : 48≤n) (hi : n≤58)
    (h : FixedTotal.InD (core n n) (y n 6 - (cgU n-delta 6))) : 56≤n ∧
    ∃ f, Gap n (target 6) f ∧ moment f unitWeight n=1 := by
  have e : E 6 ≤ n := by exact Nat.le_trans (by decide : E 6≤48) lo
  have a := gap_value e
  have td : target 6 = 16741609256306 := by unfold target; rw [show K 6=45 by decide,w45]; decide
  obtain ⟨u,hu,v,hv,z⟩ := h
  obtain ⟨f,hf,g,_⟩ := Early.lift (n:=n) (Nat.le_refl n) (t:= -target 6) ⟨v,hv,u,hu,by omega⟩
  have q : Gap n (target 6) f := ⟨hf,g⟩
  have r := necessary lo hi q
  exact ⟨r.2,f,q,r.1⟩
#print axioms difference_only
end Sixth

