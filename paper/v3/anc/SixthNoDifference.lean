import SixthPos0
namespace Sixth
open Early GapRollback JungPersistence JungEntry ConwayGuy

theorem stripOnes {j n : Nat} {f : Sign} (le : j≤n)
    (tail : ∀ i, j≤i → i<n → f i=1) :
    moment f unitWeight n = moment f unitWeight j + (n:Int) - j ∧
    moment f weight n = moment f weight j + pool n - pool j := by
  induction le with
  | refl => simp
  | @step k hk ih =>
    have prev := ih (fun i a b => tail i a (by omega))
    rw [moment,moment,pool,tail k hk (by omega),unitWeight,Int.one_mul,Int.one_mul]
    omega

theorem pivot_needed {n : Nat} {f : Sign} (hn : 7≤n)
    (g : Gap (n+1) (target 6) f) (b : moment f unitWeight (n+1)=1)
    (last : f n=1) (no : ∀ u, ¬Gap n (target 6) u) : f (p n)=1 := by
  have hp := g.1.1 (p n) (by have := (pointer hn).2.1; omega)
  have e := no (backOne n f)
  rw [rollback_iff hn g] at e
  omega

theorem reject_tail {n j : Nat} {f : Sign} (le : j≤n)
    (g : Gap n (target 6) f) (b : moment f unitWeight n=1)
    (tail : ∀ i, j≤i → i<n → f i=1)
    (cert : Excluded j (1-(n:Int)+j) (target 6 + weight n - pool n + pool j)) : False := by
  have v := g.2
  rw [expand,b,Int.one_mul] at v
  have e := stripOnes le tail
  exact cert f ⟨fun i hi => g.1.1 i (by omega),g.1.2⟩ (by omega) (by omega)

theorem td6 : target 6 = 16741609256306 := by
  unfold target
  rw [show K 6=45 by decide,w45]
  decide

theorem no56 (f : Sign) (g : Gap 56 (target 6) f) : False := by
  have b := (necessary (by decide) (by decide) g).1
  have h := (forced (by decide) (by decide) g b).2
  rw [show cut 56=38 by decide] at h
  apply reject_tail (j:=38) (by decide) g b
  · exact h
  · rw [td6,w56,s56,s38]
    exact moveTo _ _ root56 (by decide)

theorem no57 (f : Sign) (g : Gap 57 (target 6) f) : False := by
  have b := (necessary (by decide) (by decide) g).1
  have h := (forced (by decide) (by decide) g b).2
  have pivot := pivot_needed (n:=56) (by decide) g b (h 56 (by decide) (by decide)) no56
  rw [show p 56=45 by decide] at pivot
  rw [show cut 57=46 by decide] at h
  apply reject_tail (j:=45) (by decide) g b
  · intro i a z
    by_cases eq : i=45
    · rwa [eq]
    exact h i (by omega) z
  · rw [td6,w57,s57,s45]
    exact moveTo _ _ root57 (by decide)

theorem no58 (f : Sign) (g : Gap 58 (target 6) f) : False := by
  have b := (necessary (by decide) (by decide) g).1
  have h := (forced (by decide) (by decide) g b).2
  have pivot := pivot_needed (n:=57) (by decide) g b (h 57 (by decide) (by decide)) no57
  rw [show p 57=46 by decide] at pivot
  rw [show cut 58=47 by decide] at h
  apply reject_tail (j:=46) (by decide) g b
  · intro i a z
    by_cases eq : i=46
    · rwa [eq]
    exact h i (by omega) z
  · rw [td6,w58,s58,s46]
    exact moveTo _ _ root58 (by decide)

theorem no_gap {n : Nat} (lo : 48≤n) (hi : n≤58) (f : Sign) :
    ¬ Gap n (target 6) f := by
  intro g
  have := (necessary lo hi g).2
  rcases (show n=56 ∨ n=57 ∨ n=58 by omega) with rfl|rfl|rfl
  · exact no56 f g
  · exact no57 f g
  · exact no58 f g

theorem no_difference {n : Nat} (lo : 48≤n) (hi : n≤58) :
    ¬ FixedTotal.InD (core n n) (y n 6 - (cgU n-delta 6)) := by
  intro h
  obtain ⟨_,f,g,_⟩ := difference_only lo hi h
  exact no_gap lo hi f g

#print axioms no56
#print axioms no57
#print axioms no58
#print axioms no_gap
#print axioms no_difference
end Sixth

