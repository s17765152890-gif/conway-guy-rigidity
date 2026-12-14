import Claim3
import TailBridge

namespace BohmanAudit
open ConwayGuy

def Free (xs : List Nat) :=
  ¬∃ e : List Int, e.length=xs.length ∧ (∀ x∈e, step x) ∧
    (∃ x∈e, x≠0) ∧ dot e (xs.map Int.ofNat)=0

theorem nodup_of_free (xs : List Nat) (h : Free xs) : (sums xs).Nodup := by
  induction xs with
  | nil => simp [sums]
  | cons a xs ih =>
    have tail : Free xs := by
      rintro ⟨e,len,st,⟨x,hx,nz⟩,eq⟩
      exact h ⟨0::e,by simp [len],List.forall_mem_cons.mpr ⟨Or.inr (Or.inl rfl),st⟩,
        ⟨x,List.mem_cons_of_mem _ hx,nz⟩,by simp [dot,eq]⟩
    have nd := ih tail
    apply List.pairwise_append.mpr
    refine ⟨nd,List.pairwise_map.mpr (nd.imp (by intro x y ne eq; apply ne; omega)),?_⟩
    intro u hu z hz eq
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    obtain ⟨e,len,st,he⟩ := (diff_signed xs a).mp ⟨u,hu,v,hv,by omega⟩
    exact h ⟨(-1)::e,by simp [len],List.forall_mem_cons.mpr ⟨Or.inl rfl,st⟩,
      ⟨-1,by simp,by decide⟩,by simp [dot,he]; omega⟩

theorem reverse_dot (e xs : List Int) (hl : e.length=xs.length) :
    dot e.reverse xs.reverse=dot e xs := by
  have snoc (l r : List Int) (x y : Int) (len : l.length=r.length) :
      dot (l++[x]) (r++[y])=dot l r+x*y := by
    induction l generalizing r with
    | nil => cases r <;> simp_all [dot]
    | cons a l ih =>
      cases r with
      | nil => simp at len
      | cons b r =>
        simp only [List.length_cons,Nat.succ.injEq] at len
        simp [dot,ih r len,Int.add_assoc]
  induction e generalizing xs with
  | nil => cases xs <;> simp_all [dot]
  | cons a e ih =>
    cases xs with
    | nil => simp at hl
    | cons b xs =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      rw [List.reverse_cons,List.reverse_cons,snoc _ _ _ _ (by simp [hl]),ih xs hl,dot,Int.add_comm]

theorem row_order (n k : Nat) (h : k≤n) :
    ((cgTailAux n k).map Int.ofNat).reverse =
      rowFrom (fun j => (cgU j : Int)) 0 n k := by
  have last (a m : Nat) :
      rowFrom (fun j => (cgU j : Int)) a n (m+1) =
      rowFrom (fun j => (cgU j : Int)) a n m ++ [(cgU n : Int)-cgU (a+m)] := by
    induction m generalizing a with
    | zero => rfl
    | succ m ih =>
      rw [rowFrom,ih,rowFrom,show a+1+m=a+(m+1) by omega]
      rfl
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cgTailAux,List.map_cons,List.reverse_cons,ih (by omega),last,Nat.zero_add]
    have := cgU_mono (show k≤n by omega)
    congr 2
    change ((cgU n - cgU k : Nat) : Int) = _
    omega

theorem full_free (n : Nat) : Free (cgTailAux n n) := by
  have len (k : Nat) : (cgTailAux n k).length=k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [cgTailAux,ih]
  rintro ⟨e,hl,st,⟨x,hx,hz⟩,eq⟩
  apply BohmanElim.row_free n
  refine ⟨e.reverse,by simp [hl,len],by simpa using st,⟨x,by simpa using hx,hz⟩,?_⟩
  rw [← row_order n n (Nat.le_refl _),reverse_dot _ _ (by simp [hl]),eq]

theorem theorem1 (n : Nat) : (sums (cgTailAux n n)).Nodup :=
  nodup_of_free _ (full_free n)

theorem full_row {n : Nat} (hn : 2≤n) :
    (sums (cgA1 n :: cgA0 n :: cgTail n)).Nodup := by
  apply nodup_of_free
  have h : Free (cgA0 n :: cgA1 n :: cgTail n) := by
    match n with
    | 0 | 1 => omega
    | k+2 => exact full_free (k+2)
  rintro ⟨e,len,st,nz,eq⟩
  match e with
  | [] | [_] => simp at len
  | x::y::es =>
    apply h
    refine ⟨y::x::es,len,?_,?_,?_⟩
    · simp only [List.forall_mem_cons] at st ⊢
      exact ⟨st.2.1,st.1,st.2.2⟩
    · obtain ⟨z,hz,ne⟩ := nz
      exact ⟨z,by simp only [List.mem_cons] at hz ⊢; rw [or_left_comm]; exact hz,ne⟩
    · simp only [List.map_cons,dot] at eq ⊢
      omega

#print axioms theorem1
#print axioms full_row
end BohmanAudit
