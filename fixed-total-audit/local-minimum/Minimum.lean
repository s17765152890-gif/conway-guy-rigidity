import BoundTable
namespace JungMinimum
open FixedTotal.Jung13 SevenProof
set_option maxRecDepth 20000

theorem picked {k s : List Nat} (h : k.Sublist s) : k ∈ pick k.length s := by
  induction h with
  | slnil => simp [pick]
  | @cons l r a h ih =>
    cases l with
    | nil => simp [pick]
    | cons x xs => exact List.mem_append_right _ ih
  | cons₂ a h ih => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

theorem split_pair {A : List Nat} (nd : A.Nodup) (len : A.length=13)
    (ov : 11≤(seed.filter A.contains).length) :
    ∃ k∈pick 11 seed, ∃ x y : Nat, x<y ∧ A.Perm (y::x::k) := by
  let k := (seed.filter A.contains).take 11
  have kl : k.length=11 := by simp [k,Nat.min_eq_left ov]
  have ks : k.Sublist seed := (List.take_sublist _ _).trans List.filter_sublist
  have pk := picked ks
  rw [kl] at pk
  have kn := (show seed.Nodup by decide).sublist ks
  have sub (z : Nat) (h : z∈k) : z∈A :=
    List.contains_iff_mem.mp (List.mem_filter.mp (List.mem_of_mem_take h)).2
  let f := A.filter (fun z => decide (z∉k))
  have mf (z : Nat) : z∈f ↔ z∈A ∧ z∉k := by simp [f]
  have both : (f++k).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨nd.filter _,kn,?_⟩
    intro x hx y hy e
    exact ((mf x).mp hx).2 (e ▸ hy)
  have p : A.Perm (f++k) := by
    apply perm_ext nd both
    intro z
    rw [List.mem_append,mf]
    by_cases h : z∈k
    · simp [h,sub z h]
    · simp [h]
  have fl : f.length=2 := by
    have := p.length_eq
    rw [len,List.length_append,kl] at this
    omega
  obtain ⟨a,b,e⟩ : ∃ a b, f=[a,b] := by
    match f,fl with
    | [a,b],_ => exact ⟨a,b,rfl⟩
  rw [e] at p
  change A.Perm (a::b::k) at p
  have ne : a≠b := fun eq => (List.nodup_cons.mp (p.nodup_iff.mp nd)).1 (by simp [eq])
  by_cases lt : b<a
  · exact ⟨k,pk,b,a,lt,p⟩
  · exact ⟨k,pk,a,b,by omega,p.trans (List.Perm.swap _ _ _)⟩

theorem unique2566 {A : List Nat} (nd : A.Nodup) (len : A.length=13)
    (ov : 11≤(seed.filter A.contains).length) (ds : (sums A).Nodup)
    (cap : ∀ z∈A, z≤2566) : A.Perm seed := by
  obtain ⟨k,pk,x,y,lt,p⟩ := split_pair nd len ov
  obtain ⟨ij,hij,hk⟩ := List.any_eq_true.mp (List.all_eq_true.mp coverage k pk)
  have eq : core ij.1 ij.2=k := of_decide_eq_true hk
  subst k
  have cy := cap y (p.mem_iff.mpr (by simp))
  obtain ⟨rfl,rfl⟩ := all_ok hij lt cy ((Lower.sums_perm p).nodup_iff.mp ds)
  obtain ⟨ha,hb,ab⟩ := of_decide_eq_true (List.all_eq_true.mp pairs_valid ij hij)
  have hb' : ij.2∈seed.erase ij.1 := (List.mem_erase_of_ne (by omega : ij.2≠ij.1)).mpr hb
  exact p.trans ((List.Perm.swap _ _ _).trans
    (((List.perm_cons_erase hb').symm.cons ij.1).trans (List.perm_cons_erase ha).symm))

theorem minimum2567 {A : List Nat} (nd : A.Nodup) (len : A.length=13)
    (_positive : ∀ z∈A, 0<z) (ov : 11≤(seed.filter A.contains).length)
    (ds : (sums A).Nodup) (different : ¬A.Perm seed) :
    ∃ z∈A, 2567≤z := by
  by_cases h : ∃ z∈A, 2567≤z
  · exact h
  · apply False.elim
    apply different (unique2566 nd len ov ds _)
    intro z hz
    have bad : ¬2567≤z := fun he => h ⟨z,hz,he⟩
    omega

#print axioms certify
#print axioms coverage
#print axioms all_ok
#print axioms unique2566
#print axioms minimum2567
end JungMinimum
