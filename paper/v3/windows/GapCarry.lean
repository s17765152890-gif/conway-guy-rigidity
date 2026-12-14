import GapReflect
namespace CGGap
open BohmanWindow ConwayGuy DigitTransfer

/-- Adding one copy of u[6]=24 and allowing an arbitrarily long prefix
can still lose the required count. A universal one-digit lift would be false. -/
theorem carry_obstruction :
    Z 7 58 6 ∧ Z 8 (58+(cgU 6:Int)) 6 ∧
    (∀ n, ¬Z n (58+(cgU 6:Int)) 7) := by
  refine ⟨?_,?_,?_⟩
  · exact word_cert 2002020 7 (by decide) (by decide) (by decide)
  · exact word_cert 2202000 8 (by decide) (by decide) (by decide)
  · intro n z
    obtain ⟨a,b,r,w,t⟩ := z
    change (a:Int)=82 at w
    have test : Z 8 82 7 := by
      refine ⟨a,b,?_,w,t⟩
      by_cases h : n≤8
      · exact pad r h
      · apply trim (by omega : 8≤n) _ r
        intro i lo
        have g := cgU_mono lo
        change 84≤cgU i at g
        omega
    have y := shortTest_complete test
    have x : shortTest 8 82 7=false := by decide +kernel
    rw [x] at y
    contradiction

/-- One-step monotonicity is immediate when the representation avoids
the last block. This isolates the only remaining case in a one-layer reduction. -/
theorem short_next {p : Nat} {s δ : Int} (hp : 3≤p)
    (h : Z (T (p-1)) (E (T p)+50*s) ((T p:Int)-3-δ)) : Mirror (p+1) s δ := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
  rw [Nat.succ_sub_one] at h
  exact (ShortMirror.next (by omega : 2≤p) h).toMirror

#print axioms carry_obstruction
#print axioms short_next
end CGGap
