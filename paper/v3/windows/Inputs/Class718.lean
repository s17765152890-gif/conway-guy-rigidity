import Lower

namespace Class718
open Lower

def params : List Nat := [285,287,288,290,291,292,293,294,295,296,297,298,299,300,302]
def tail : List Nat := [510,550,570,581,587,590,592,593,594,718]
def family (t : Nat) := t :: tail

-- Completeness of the signed-difference mask supplies positive certificates too.
theorem sumBound {l : List Nat} {u : Nat} (h : u ∈ sums l) : u ≤ l.sum := by
  induction l generalizing u with
  | nil => simpa [sums] using h
  | cons a t ih =>
    simp only [sums, List.mem_append, List.mem_map] at h
    simp only [List.sum_cons]
    rcases h with h | ⟨w,hw,rfl⟩
    · have := ih h; omega
    · have := ih hw; omega

theorem maskComplete {l : List Nat} {u v i : Nat} (hu : u ∈ sums l) (hv : v ∈ sums l)
    (eq : i+v=l.sum+u) : (differences l).testBit i = true := by
  induction l generalizing u v i with
  | nil =>
    simp [sums] at hu hv
    subst u; subst v
    apply Nat.testBit_one_eq_true_iff_self_eq_zero.mpr
    simpa using eq
  | cons a t ih =>
    simp only [sums,List.mem_append,List.mem_map] at hu hv
    simp only [List.sum_cons] at eq
    simp only [differences,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq]
    rcases hu with hu | ⟨p,hp,rfl⟩ <;> rcases hv with hv | ⟨q,hq,rfl⟩
    · have := sumBound hv
      exact Or.inl (Or.inr ⟨by omega, ih hu hv (by omega)⟩)
    · exact Or.inl (Or.inl (ih hu hq (by omega)))
    · have := sumBound hv
      exact Or.inr ⟨by omega, ih hp hv (by omega)⟩
    · have := sumBound hq
      exact Or.inl (Or.inr ⟨by omega, ih hp hq (by omega)⟩)

def works : List Nat → Bool
  | [] => true
  | a::t => !(forbidden t).testBit a && works t

theorem works_sound {l : List Nat} (h : works l = true) : (sums l).Nodup := by
  induction l with
  | nil => decide
  | cons a t ih =>
    obtain ⟨no,ht⟩ := Bool.and_eq_true_iff.mp h
    have nd := ih ht
    apply List.pairwise_append.mpr
    refine ⟨nd, List.pairwise_map.mpr (nd.imp (by intro x y hn he; apply hn; omega)), ?_⟩
    intro u hu z hz eq
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    have found : (forbidden t).testBit a = true := by
      rw [forbidden,Nat.testBit_shiftRight]
      exact maskComplete hu hv (by omega)
    simp [found] at no

set_option maxRecDepth 10000
set_option exponentiation.threshold 10000
set_option maxHeartbeats 4000000

def row (a b x : Nat) : Bool :=
  let m := forbidden (core a b)
  m.testBit x || m.testBit 718 || m.testBit (718-x) || m.testBit (x+718) ||
    params.any (fun t => (718::x::core a b).isPerm (family t))

private theorem rows : seed.all (fun a => seed.all (fun b => decide (b ≤ a) ||
    (List.range 718).all (row a b))) = true := by decide

def Attains (l : List Nat) : Prop :=
  TwoReplacements l ∧ 718 ∈ l ∧ (∀ z ∈ l, z ≤ 718) ∧ (sums l).Nodup

theorem exhaustive {l : List Nat} (h : Attains l) : ∃ t ∈ params, l.Perm (family t) := by
  obtain ⟨⟨a,ha,b,hb,hab,x,y,_,hxy,p⟩,hm,bd,nd⟩ := h
  have no : 718 ∉ core a b := by
    intro hc
    have hs : 718 ∈ seed := List.mem_of_mem_erase (List.mem_of_mem_erase hc)
    exact (by decide : 718 ∉ seed) hs
  have hm' := p.mem_iff.mp hm
  simp only [List.mem_cons] at hm'
  have by' := bd y (p.mem_iff.mpr (by simp))
  have ey : y=718 := by rcases hm' with h | h | h <;> first | omega | exact False.elim (no h)
  subst y
  obtain ⟨f,g,i,j⟩ := fourTests hxy ((sums_perm p).nodup_iff.mp nd)
  have r := List.all_eq_true.mp (List.all_eq_true.mp rows a ha) b hb
  have nba : ¬ b ≤ a := by omega
  simp only [nba,decide_false,Bool.false_or] at r
  have v := List.all_eq_true.mp r x (List.mem_range.mpr hxy)
  simp only [row,f,g,i,j,Bool.false_or,List.any_eq_true] at v
  obtain ⟨t,ht,hp⟩ := v
  exact ⟨t,ht,p.trans (List.isPerm_iff.mp hp)⟩

private theorem positives : params.all (fun t => works (family t)) = true := by decide
private theorem shape : params.all (fun t => decide (0<t ∧ t<718) &&
    (family t).isPerm (718::t::core 285 433) &&
    (family t).all (fun z => decide (z≤718))) = true := by decide

theorem realized {t : Nat} (ht : t ∈ params) : Attains (family t) := by
  have s := List.all_eq_true.mp shape t ht
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff,List.all_eq_true] at s
  exact ⟨⟨285,by decide,433,by decide,by decide,t,718,s.1.1.1,s.1.1.2,s.1.2⟩,
    by simp [family,tail],s.2,works_sound (List.all_eq_true.mp positives t ht)⟩

theorem classification (l : List Nat) : Attains l ↔ ∃ t ∈ params, l.Perm (family t) := by
  refine ⟨exhaustive, ?_⟩
  rintro ⟨t,ht,p⟩
  obtain ⟨⟨a,ha,b,hb,hab,x,y,hx,hy,q⟩,hm,bd,nd⟩ := realized ht
  exact ⟨⟨a,ha,b,hb,hab,x,y,hx,hy,p.trans q⟩,p.mem_iff.mpr hm,
    fun z hz => bd z (p.mem_iff.mp hz),(sums_perm p).nodup_iff.mpr nd⟩

theorem fifteen : params.length = 15 ∧ params.Nodup := by decide
theorem distinctClasses {s t : Nat} (p : (family s).Perm (family t)) : s=t := by
  have aux : ∀ {a b : List Nat}, a.Perm b → a.sum = b.sum := by
    intro a b hp
    induction hp with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp [Nat.add_left_comm]
    | trans _ _ h₁ h₂ => exact h₁.trans h₂
  have h := aux p
  simpa [family] using h

theorem notSeed {t : Nat} (p : (family t).Perm seed) : False := by
  have h718 : 718 ∈ seed := p.mem_iff.mp (by simp [family, tail])
  exact (by decide : 718 ∉ seed) h718

private theorem seed_works : works seed = true := by decide

theorem seed_valid :
    TwoReplacements seed ∧ (∀ z ∈ seed, z ≤ 718) ∧ (sums seed).Nodup := by
  refine ⟨⟨285, by decide, 433, by decide, by decide, 285, 433, by decide, by decide, ?_⟩,
    ?_, works_sound seed_works⟩
  · exact List.isPerm_iff.mp (by decide : seed.isPerm (433 :: 285 :: core 285 433) = true)
  · intro z hz
    have h := List.all_eq_true.mp (by decide : seed.all (fun z => decide (z ≤ 718)) = true) z hz
    exact of_decide_eq_true h

theorem complete718 (l : List Nat) :
    (TwoReplacements l ∧ (∀ z ∈ l, z ≤ 718) ∧ (sums l).Nodup) ↔
    (l.Perm seed ∨ ∃ t ∈ params, l.Perm (family t)) := by
  constructor
  · rintro ⟨near, bd, nd⟩
    by_cases h718 : 718 ∈ l
    · exact Or.inr (exhaustive ⟨near, h718, bd, nd⟩)
    · refine Or.inl (unique717 l near ?_ nd)
      intro z hz
      have hle := bd z hz
      have hne : z ≠ 718 := fun h => h718 (h ▸ hz)
      omega
  · rintro (p | ⟨t, ht, p⟩)
    · obtain ⟨⟨a, ha, b, hb, hab, x, y, hx, hy, q⟩, bd, nd⟩ := seed_valid
      exact ⟨⟨a, ha, b, hb, hab, x, y, hx, hy, p.trans q⟩,
        fun z hz => bd z (p.mem_iff.mp hz), (sums_perm p).nodup_iff.mpr nd⟩
    · have ha := (classification l).mpr ⟨t, ht, p⟩
      exact ⟨ha.1, ha.2.2.1, ha.2.2.2⟩

#print axioms classification
#print axioms complete718
#print axioms realized
#print axioms fifteen
#print axioms distinctClasses
#print axioms notSeed
end Class718
