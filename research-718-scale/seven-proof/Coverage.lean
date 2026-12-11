import Class718

namespace SevenProof
open Lower

def pick : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, a::s => (pick n s).map (a::·) ++ pick (n+1) s

theorem filter_picked (s : List Nat) (p : Nat → Bool) :
    s.filter p ∈ pick (s.filter p).length s := by
  induction s with
  | nil => simp [pick]
  | cons a s ih =>
    cases h : p a
    · simp only [List.filter_cons_of_neg (by simp [h] : ¬p a = true)]
      generalize he : (s.filter p).length = n at *
      cases n with
      | zero => have : s.filter p = [] := List.length_eq_zero_iff.mp he
                simp [this,pick]
      | succ n => exact List.mem_append_right _ ih
    · simp only [List.filter_cons_of_pos h,List.length_cons,pick]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

theorem perm_ext {l r : List Nat} (hl : l.Nodup) (hr : r.Nodup)
    (same : ∀ z, z∈l ↔ z∈r) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact .nil
    | cons a r => exact False.elim (by simpa using (same a).mpr (by simp))
  | cons a t ih =>
    have ha := (same a).mp (by simp)
    apply (List.Perm.cons a _).trans (List.perm_cons_erase ha).symm
    apply ih (List.nodup_cons.mp hl).2 (hr.erase a)
    intro z
    by_cases e : z=a
    · subst z
      simp [(List.nodup_cons.mp hl).1,hr.not_mem_erase]
    · simpa [List.mem_erase_of_ne e,e] using same z

/-- A list is any enumeration of the input set. The intersection is counted on S. -/
theorem decompose {l : List Nat} (nd : l.Nodup) (len : l.length=11) (hm : 718∈l)
    (pos : ∀ z∈l, 0<z) (cap : ∀ z∈l, z≤718)
    (overlap : (seed.filter l.contains).length=7) :
    ∃ k∈pick 7 seed, ∃ x y z, 0<x ∧ x<y ∧ y<z ∧ z<718 ∧
      x∉seed ∧ y∉seed ∧ z∉seed ∧ l.Perm (z::y::x::718::k) := by
  let k := seed.filter l.contains
  let f := l.filter (fun x => decide (x≠718 ∧ x∉seed))
  let g := f.mergeSort (fun a b => decide (b≤a))
  have pk := List.mergeSort_perm f (fun a b => decide (b≤a))
  have seedND : seed.Nodup := by decide
  have kn : k.Nodup := seedND.filter _
  have fn' : f.Nodup := nd.filter _
  have gn : g.Nodup := pk.nodup_iff.mpr fn'
  have hk : ∀ z, z∈k ↔ z∈seed ∧ z∈l := by intro z; simp [k]
  have hf : ∀ z, z∈g ↔ z∈l ∧ z≠718 ∧ z∉seed := by
    intro z; rw [pk.mem_iff]; simp [f]
  have ns : 718∉seed := by decide
  have rk : (718::k).Nodup := List.nodup_cons.mpr ⟨fun h => ns ((hk _).mp h).1,kn⟩
  have both : (g++718::k).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨gn,rk,?_⟩
    intro z hz t ht eq
    subst t
    rcases List.mem_cons.mp ht with e|e
    · exact ((hf _).mp hz).2.1 e
    · exact ((hf _).mp hz).2.2 ((hk _).mp e).1
  have p : l.Perm (g++718::k) := by
    apply perm_ext nd both
    intro z
    simp only [List.mem_append,List.mem_cons,hf,hk]
    by_cases e : z=718 <;> by_cases s : z∈seed <;> simp_all
  have lg : g.length=3 := by
    have eq := p.length_eq
    have ck : k.length=7 := overlap
    simp only [List.length_append,List.length_cons,ck,len] at eq
    omega
  obtain ⟨z,y,x,eg⟩ : ∃ z y x, g=[z,y,x] := by
    generalize h : g=t at lg ⊢
    cases t with
    | nil => simp at lg
    | cons z t => cases t with
      | nil => simp at lg
      | cons y t => cases t with
        | nil => simp at lg
        | cons x t => cases t <;> simp_all
  have sort : g.Pairwise (fun a b => decide (b≤a) = true) :=
    List.sorted_mergeSort (by intro a b c; simp only [decide_eq_true_eq]; omega)
      (by intro a b; simp; omega) f
  rw [eg] at sort gn hf p
  simp [List.pairwise_cons] at sort gn
  have xx := (hf x).mp (by simp)
  have yy := (hf y).mp (by simp)
  have zz := (hf z).mp (by simp)
  have kz := cap z zz.1
  have hxy : x<y := by omega
  have hyz : y<z := by omega
  have hz : z<718 := by have := zz.2.1; omega
  exact ⟨k,overlap ▸ filter_picked seed l.contains,x,y,z,pos x xx.1,hxy,hyz,hz,
    xx.2.2,yy.2.2,zz.2.2,p⟩

end SevenProof
