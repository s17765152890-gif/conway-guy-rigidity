import GapCorner
namespace CGGap
open BohmanWindow ConwayGuy JungPersistence

theorem corner_bridge {k : Nat} (hk : 2≤k) :
    let a := T k
    let c := T (k+1)
    let n := T (k+2)+1
    2*(c:Int)-a-n= -2 ∧ 2*P c-P a-P n= -weight n-weight a := by
  have a := tri_step k
  have b := tri_step (k+1)
  have br := reflect_bridge hk
  have x := tri_lower hk
  have xa := mass_full x
  have xc := mass_full (by omega : 3≤T (k+1))
  have xn := mass_full (by omega : 3≤T (k+1+1)+1)
  dsimp only
  rw [show k+2=k+1+1 by rfl]
  unfold E at br
  unfold weight
  omega

/-- Reflect one particular row, rather than just its existence.
When the earlier row is fixed the extension by two blocks is unique. -/
theorem reflected_row {m k : Nat} {f : Sign} (hk : 2≤k) (h : HitRow m (T k) 1 f)
    (sm : Early.Small (T (k+2)+1) f) :
    HitRow m (T (k+2)+1) (-1) f ↔ Corner (T k) (T (k+1)) (T (k+2)+1) f := by
  have a := tri_mono (show k≤k+1 by omega)
  have b := tri_mono (show k+1≤k+2 by omega)
  have e := corner_bridge hk
  obtain ⟨adm,count,value⟩ := hitRow_iff.mp h
  rw [Int.one_mul] at value
  rw [hitRow_iff,corner_iff (by omega) sm,Int.neg_one_mul]
  have eq := split_moments a (by omega : T (k+1)≤T (k+2)+1)
  constructor
  · rintro ⟨_,c,v⟩; omega
  · intro z; exact ⟨⟨sm,adm.2⟩,by omega,by omega⟩

/-- At the first dimension for negative bias, the entire pair of
trailing blocks is forced. This is a coefficient-by-coefficient iff. -/
theorem opposite_rows {m : Nat} {f : Sign} (hm : 1≤m) :
    HitRow m (opposite m) (-1) f ↔
    HitRow m (T (m+5)) 1 f ∧ Corner (T (m+5)) (T (m+6)) (opposite m) f := by
  have h : JungEntry.K m≤opposite m := by
    have := bias_thresholds_ordered hm; omega
  constructor
  · intro r
    obtain ⟨k,high,low,p⟩ := reverse_row_cut hm h r
    have eq : k=m+5 := by
      unfold opposite at low
      have := tri_le_iff.mp (show T (k+2)≤T (m+7) by omega)
      omega
    subst k
    exact ⟨p,(reflected_row (by omega : 2≤m+5) p r.1.1.1).mp r⟩
  · rintro ⟨p,c⟩
    apply (reflected_row (by omega : 2≤m+5) p _).mpr c
    intro i hi
    by_cases e : i<T (m+5)
    · exact p.1.1.1 i e
    rw [c i (by omega) hi]; split <;> decide

/-- At the first balanced collision the final coefficient is forced by
the absence of the other two biases one dimension earlier. -/
theorem balanced_rows {m : Nat} {f : Sign} (hm : 1≤m) :
    HitRow m (N m+1) 0 f ↔ HitRow m (N m) 1 f ∧ f (N m)= -1 := by
  have br := bias_thresholds_ordered hm
  constructor
  · intro r
    obtain ⟨adm,c,v⟩ := hitRow_iff.mp r
    rw [moment,unitWeight,Int.mul_one] at c
    rw [Int.zero_mul,moment] at v
    have prev : HitRow m (N m) (-f (N m)) f :=
      hitRow_iff.mpr ⟨⟨fun i l => adm.1 i (by omega),adm.2⟩,by omega,by rw [Int.neg_mul]; omega⟩
    have spec := (bias_spectrum hm (Nat.le_of_lt br.1) _).mp ⟨f,prev⟩
    have e : -f (N m)=1 := by omega
    rw [e] at prev
    exact ⟨prev,by omega⟩
  · rintro ⟨p,e⟩
    obtain ⟨adm,c,v⟩ := hitRow_iff.mp p
    rw [Int.one_mul] at v
    refine hitRow_iff.mpr ⟨⟨?_,adm.2⟩,?_,?_⟩
    · intro i l
      by_cases z : i=N m
      · rw [z,e]; decide
      exact adm.1 i (by omega)
    · rw [moment,unitWeight,c,e]; decide
    · rw [moment,v,e,Int.neg_one_mul,Int.zero_mul]; omega

#print axioms corner_bridge
#print axioms reflected_row
#print axioms opposite_rows
#print axioms balanced_rows
end CGGap
