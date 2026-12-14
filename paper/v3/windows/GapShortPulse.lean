import GapOppositeBound
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy DigitTransfer JungPersistence

/-- For either sign, complement the respective coefficient row so both
problems have the same digit count. -/
theorem two_sign_digits {m n : Nat} (hn : 3≤n) :
    (GapAt m n 1 ↔ Z n (E n-GapRollback.target m) ((n:Int)-3)) ∧
    (GapAt m n (-1) ↔ Z n (E n+GapRollback.target m) ((n:Int)-3)) := by
  have cnt := CDescent.slot_count hn
  constructor
  · rw [gap_at_digits,Int.one_mul]
    unfold E retained weight
    constructor <;> intro h <;> apply h.change <;> omega
  · have swap : GapAt m n (-1) ↔
        Z n (retained n+(-weight n+GapRollback.target m)) ((slots n:Int)+(-1)) := by
      rw [digits_iff]
      constructor
      · rintro ⟨f,⟨a,v⟩,e⟩
        rw [GapRollback.expand,e,Int.neg_one_mul] at v
        exact ⟨f,a,by omega,e⟩
      · rintro ⟨f,a,v,e⟩
        refine ⟨f,⟨a,?_⟩,e⟩
        rw [GapRollback.expand,e,Int.neg_one_mul,v]; omega
    rw [swap]
    unfold E retained weight
    constructor <;> intro h <;> apply h.change <;> omega

theorem increment_E {n : Nat} (hn : 3≤n) :
    E (n+1)=E n+cgU (p n) := by
  have a := full_inc n (by omega)
  have b := mass_full hn
  have c := mass_full (by omega : 3≤n+1)
  unfold E p; omega

/-- A solution strictly below the next pivot continues forever.
Each pivot is used once or twice, hence its digit stays at most two.
No sign condition on the displacement is needed. -/
theorem short_forever {s n : Nat} {w : Int} (hs : 7≤s) (le : s≤n)
    (short : Z (p s) (E s+w) ((s:Int)-3)) :
    Z n (E n+w) ((n:Int)-3) := by
  obtain ⟨low,high,move,next⟩ := pointer hs
  by_cases e : s=n
  · subst n; exact short.pad (by omega)
  have inc := increment_E (by omega : 3≤s)
  have one : Z (p s+1) (E (s+1)+w) (((s+1:Nat):Int)-3) := by
    have h := short.add low 1 (by decide)
    rw [Int.natCast_one,Int.one_mul] at h
    exact h.change (by omega) (by omega)
  rcases move with stay|step
  · by_cases x : n=s+1
    · subst n; exact one.pad (by omega)
    have hop := (pointer (show 7≤s+1 by omega)).2.2.2 stay
    have inc2 := increment_E (by omega : 3≤s+1)
    rw [stay] at inc2
    apply short_forever (by omega : 7≤s+1+1) (by omega : s+1+1≤n)
    rw [hop,stay]
    exact (short.add low 2 (by decide)).change (by omega) (by omega)
  · apply short_forever (by omega : 7≤s+1) (by omega : s+1≤n)
    rwa [step]
termination_by n-s

/-- Reflect a positive-bias solution at T(k) about the intermediate
triangle. The reflected solution at T(k+2)+1 is already short enough
to propagate without any additional assumption on the original row. -/
theorem reflect_positive {m k : Nat} (hk : 2≤k) (hit : GapAt m (T k) 1) :
    Z (p (T (k+2)+1)) (E (T (k+2)+1)+GapRollback.target m) (((T (k+2)+1:Nat):Int)-3) := by
  have a := tri_step k
  have b := tri_step (k+1)
  have low := tri_lower hk
  have pulse := (two_sign_digits low).1.mp hit
  have mirror := (pulse.pad (by omega : T k≤T (k+1))).reflect (by omega)
  have eq : p (T (k+2)+1)=T (k+1) := guide_block (k+1) 0 (by omega)
  rw [eq,show k+2=k+1+1 by rfl]
  have bridge := reflect_bridge hk
  exact mirror.change (by omega) (by omega)

#print axioms two_sign_digits
#print axioms increment_E
#print axioms short_forever
#print axioms reflect_positive
end CGGap
