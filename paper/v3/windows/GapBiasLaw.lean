import GapShortPulse
namespace CGGap
open BohmanWindow ConwayGuy DigitTransfer JungPersistence

theorem gap_minus {m n : Nat} (hm : 1≤m) (kn : JungEntry.K m≤n) :
    GapAt m n (-1) ↔ opposite m≤n := by
  constructor
  · exact reverse_bound hm kn
  intro late
  have lo := entry_floor hm
  have high := (start_bracket hm).2
  have pos := (gap_plus hm (tri_mono (by omega : m+3≤m+5))).mpr high
  have br := reflect_positive (by omega : 2≤m+5) pos
  have k : JungEntry.K m≤T (m+7) := tri_mono (by omega : m+3≤m+7)
  apply (two_sign_digits (by omega : 3≤n)).2.mpr
  exact short_forever (by omega : 7≤T (m+7)+1) late br

/-- Full signed spectrum in the negative-gap convention.
The sign of b counts the excess on the side containing y. -/
theorem bias_spectrum {m n : Nat} (hm : 1≤m) (kn : JungEntry.K m≤n) (b : Int) :
    GapAt m n b ↔
    (b=1 ∧ N m≤n) ∨ (b=0 ∧ N m+1≤n) ∨ (b= -1 ∧ opposite m≤n) := by
  constructor
  · intro h
    have late := h.late hm kn
    have le := entry_before hm
    have rng : b= -1 ∨ b=0 ∨ b=1 := by
      obtain ⟨f,q,rfl⟩ := h
      exact bias_range_full hm (by omega) q
    rcases rng with rfl|rfl|rfl
    · exact Or.inr (Or.inr ⟨rfl,(gap_minus hm kn).mp h⟩)
    · exact Or.inr (Or.inl ⟨rfl,(gap_balance hm kn).mp h⟩)
    · exact Or.inl ⟨rfl,late⟩
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩)
    · exact (gap_plus hm kn).mpr h
    · exact (gap_balance hm kn).mpr h
    · exact (gap_minus hm kn).mpr h

theorem bias_thresholds_ordered {m : Nat} (hm : 1≤m) :
    JungEntry.K m<N m ∧ N m+1<opposite m := by
  have e := entry_before hm
  unfold Early.E at e
  have k := (start_bracket hm).2
  have r := tri_strict (show m+5<m+7 by omega)
  unfold opposite; omega

theorem positive_gap_spectrum {m n : Nat} (hm : 1≤m) (kn : JungEntry.K m≤n) (b : Int) :
    (∃ f : Sign, Early.Admissible n f ∧ Early.val n f n=GapRollback.target m ∧
        moment f unitWeight n=b) ↔
    (b= -1 ∧ N m≤n) ∨ (b=0 ∧ N m+1≤n) ∨ (b=1 ∧ opposite m≤n) := by
  have flip : (∃ f : Sign, Early.Admissible n f ∧ Early.val n f n=GapRollback.target m ∧
        moment f unitWeight n=b) ↔ GapAt m n (-b) := by
    constructor
    · rintro ⟨f,a,v,e⟩
      rw [GapRollback.expand] at v
      refine ⟨_,⟨negate_adm a,?_⟩,by rw [negate_moment,e]⟩
      rw [GapRollback.expand,negate_moment,negate_moment,Int.neg_mul]; omega
    · rintro ⟨f,⟨a,v⟩,e⟩
      rw [GapRollback.expand] at v
      refine ⟨_,negate_adm a,?_,by rw [negate_moment,e]; omega⟩
      rw [GapRollback.expand,negate_moment,negate_moment,Int.neg_mul]; omega
  rw [flip,bias_spectrum hm kn]
  omega

#print axioms gap_minus
#print axioms bias_spectrum
#print axioms bias_thresholds_ordered
#print axioms positive_gap_spectrum
end CGGap
