import ConwayGuy
import SuffixBridge

namespace BohmanAudit

/-- Read weights in the order supplied. The final gap is measured from zero. -/
def gaps : List Nat → List Int
  | [] => []
  | a :: xs => ((a : Int) - (xs.headD 0 : Int)) :: gaps xs

theorem gaps_sum (xs : List Nat) : (gaps xs).sum = (xs.headD 0 : Int) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [gaps, ih]

theorem suffix_gaps (xs : List Nat) : suffix (gaps xs) = xs.map Int.ofNat := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [gaps, suffix, gaps_sum, ih]

def Signed (xs : List Nat) (t : Int) :=
  ∃ e : List Int, e.length = xs.length ∧ (∀ x ∈ e, step x) ∧ dot e (xs.map Int.ofNat) = t

def Diff (xs : List Nat) (t : Int) :=
  ∃ u ∈ sums xs, ∃ v ∈ sums xs, (u : Int) - v = t

theorem signed_cons (a : Nat) (xs : List Nat) (t : Int) :
    Signed (a :: xs) t ↔ Signed xs t ∨ Signed xs (t-a) ∨ Signed xs (t+a) := by
  constructor
  · rintro ⟨e,len,steps,eq⟩
    cases e with
    | nil => simp at len
    | cons x es =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [List.forall_mem_cons] at steps
      simp only [List.map_cons,dot] at eq
      rcases steps.1 with h | h | h <;> subst x <;> simp at eq
      · exact Or.inr (Or.inr ⟨es,len,steps.2,by omega⟩)
      · exact Or.inl ⟨es,len,steps.2,by omega⟩
      · exact Or.inr (Or.inl ⟨es,len,steps.2,by omega⟩)
  · rintro (⟨e,hl,hs,he⟩ | ⟨e,hl,hs,he⟩ | ⟨e,hl,hs,he⟩)
    · exact ⟨0::e,by simp [hl],List.forall_mem_cons.mpr ⟨Or.inr (Or.inl rfl),hs⟩,by simp [dot,he]⟩
    · exact ⟨1::e,by simp [hl],List.forall_mem_cons.mpr ⟨Or.inr (Or.inr rfl),hs⟩,by simp [dot,he] <;> omega⟩
    · refine ⟨(-1)::e,by simp [hl],List.forall_mem_cons.mpr ⟨Or.inl rfl,hs⟩,?_⟩
      simp [dot,he] <;> omega

theorem diff_cons (a : Nat) (xs : List Nat) (t : Int) :
    Diff (a :: xs) t ↔ Diff xs t ∨ Diff xs (t-a) ∨ Diff xs (t+a) := by
  unfold Diff
  simp only [sums,List.mem_append,List.mem_map]
  constructor
  · rintro ⟨u,hu,v,hv,eq⟩
    rcases hu with hu | ⟨p,hp,rfl⟩ <;> rcases hv with hv | ⟨q,hq,rfl⟩
    · exact Or.inl ⟨_,hu,_,hv,eq⟩
    · exact Or.inr (Or.inr ⟨_,hu,_,hq,by omega⟩)
    · exact Or.inr (Or.inl ⟨_,hp,_,hv,by omega⟩)
    · exact Or.inl ⟨_,hp,_,hq,by omega⟩
  · rintro (⟨u,hu,v,hv,eq⟩ | ⟨u,hu,v,hv,eq⟩ | ⟨u,hu,v,hv,eq⟩)
    · exact ⟨_,Or.inl hu,_,Or.inl hv,eq⟩
    · exact ⟨_,Or.inr ⟨u,hu,rfl⟩,_,Or.inl hv,by omega⟩
    · exact ⟨_,Or.inl hu,_,Or.inr ⟨v,hv,rfl⟩,by omega⟩

theorem diff_signed (xs : List Nat) (t : Int) : Diff xs t ↔ Signed xs t := by
  induction xs generalizing t with
  | nil => simp [Diff,Signed,sums,dot]
  | cons a xs ih => rw [diff_cons,signed_cons,ih,ih,ih]

theorem diff_smooth (xs : List Nat) (t : Int) :
    Diff xs t ↔ ∃ v : List Int, v.length=xs.length ∧ smooth 0 v ∧ dot v (gaps xs)=t := by
  rw [diff_signed]
  have len : (gaps xs).length=xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [gaps,ih]
  constructor
  · rintro ⟨e,hl,hs,he⟩
    refine ⟨prefixCoeffs 0 e, by simpa using hl, (smooth_iff ..).mpr (by rwa [inverse_left]), ?_⟩
    rwa [← suffix_dot _ _ (hl.trans len.symm),suffix_gaps]
  · rintro ⟨v,hl,hs,he⟩
    let e := increments 0 v
    have inv : prefixCoeffs 0 e=v := inverse_right 0 v
    have le : e.length=xs.length := by rw [← prefix_length 0 e,inv,hl]
    refine ⟨e, le, (smooth_iff ..).mp hs,?_⟩
    rwa [← suffix_gaps,suffix_dot _ _ (le.trans len.symm),inv]

theorem cgTail_diff (n : Nat) (t : Int) :
    Diff (ConwayGuy.cgTail n) t ↔ ∃ v : List Int,
      v.length=(ConwayGuy.cgTail n).length ∧ smooth 0 v ∧
      dot v (gaps (ConwayGuy.cgTail n))=t := diff_smooth _ _

#print axioms cgTail_diff
end BohmanAudit
