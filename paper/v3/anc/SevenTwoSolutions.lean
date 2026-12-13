import SevenScaleFinal

namespace SevenProof.TwoSolutions
open Lower

def first : List Nat := [148,296,510,581,587,590,592,593,594,698,718]
def second : List Nat := [148,296,550,581,587,590,592,593,594,658,718]
def k₁ : List Nat := [510,581,587,590,592,593,594]
def k₂ : List Nat := [550,581,587,590,592,593,594]
def base (k : List Nat) := 148::296::718::k
def Good (A : List Nat) : Prop :=
  A.Nodup ∧ A.length=11 ∧ (∀ a∈A, 0<a) ∧ 718∈A ∧ (∀ a∈A, a≤718) ∧
    (seed.filter A.contains).length=7 ∧ (sums A).Nodup

theorem works_complete {l : List Nat} (h : (sums l).Nodup) : Class718.works l=true := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [Class718.works,clear h,ih (List.pairwise_append.mp h).1]

def cores := (pick 7 seed).filter (fun k => k.contains 592)
def live := cores.filter (fun k => Class718.works (base k))
def expected (k : List Nat) : Nat :=
  if k=k₁ then 2^698 else if k=k₂ then 2^658 else 0
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
theorem census : cores.length=210 ∧ live.length=16 := by decide
theorem mask_table : live.all (fun k => decide (allowed (base k) 0=expected k))=true := by decide

theorem one_free {A : List Nat} (good : Good A) :
    ∃ k∈cores, ∃ q, 0<q ∧ q<718 ∧ q∉seed ∧ A.Perm (q::base k) := by
  rcases good with ⟨nd,len,pos,hm,cap,ov,ds⟩
  obtain ⟨ha,hb,hc⟩ := seven_retained_forces_scale nd len pos hm cap ov ds
  let k := seed.filter A.contains
  have memk : ∀ z, z∈k ↔ z∈seed ∧ z∈A := by intro z; simp [k]
  have kn : k.Nodup := (show seed.Nodup by decide).filter _
  have bn : (base k).Nodup := by
    have e₁ : 148∉k := fun h => (show 148∉seed by decide) ((memk _).mp h).1
    have e₂ : 296∉k := fun h => (show 296∉seed by decide) ((memk _).mp h).1
    have e₃ : 718∉k := fun h => (show 718∉seed by decide) ((memk _).mp h).1
    simp [base,List.nodup_cons,kn,e₁,e₂,e₃]
  have sub : ∀ z∈base k, z∈A := by
    intro z h
    simp only [base,List.mem_cons] at h
    rcases h with rfl|rfl|rfl|h <;> first | assumption | exact ((memk _).mp h).2
  let extra := A.filter (fun z => decide (z∉base k))
  have memE : ∀ z, z∈extra ↔ z∈A ∧ z∉base k := by intro z; simp [extra]
  have nn : (extra++base k).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨nd.filter _,bn,?_⟩
    intro a h b j e
    exact ((memE _).mp h).2 (e ▸ j)
  have perm : A.Perm (extra++base k) := by
    apply perm_ext nd nn
    intro z
    simp only [List.mem_append,memE]
    by_cases h : z∈base k <;> simp_all
  have le : extra.length=1 := by
    have h := perm.length_eq
    have kl : k.length=7 := ov
    simp [base,kl,len] at h
    omega
  obtain ⟨q,eq⟩ : ∃ q, extra=[q] := by
    cases h : extra with
    | nil => simp [h] at le
    | cons q t =>
      have hl : t.length+1=1 := by simpa only [h,List.length_cons] using le
      have := List.length_eq_zero_iff.mp (show t.length=0 by omega)
      exact ⟨q,by simp [this]⟩
  have qe := (memE q).mp (by simp [eq])
  have qm : q≠718 := by intro e; exact qe.2 (by simp [base,e])
  have qs : q∉seed := by
    intro h
    exact qe.2 (by simp [base,(memk q).mpr ⟨h,qe.1⟩])
  have pickk : k∈pick 7 seed := ov ▸ filter_picked seed A.contains
  have ck : k∈cores := List.mem_filter.mpr ⟨pickk,by simpa using (memk 592).mpr ⟨by decide,hc⟩⟩
  exact ⟨k,ck,q,pos _ qe.1,by have := cap q qe.1; omega,qs,by simpa [eq] using perm⟩

theorem complete {A : List Nat} (good : Good A) : A.Perm first ∨ A.Perm second := by
  obtain ⟨k,hk,q,pos,cap,freshq,p⟩ := one_free good
  have ds := (sums_perm p).nodup_iff.mp good.2.2.2.2.2.2
  have hl : k∈live := List.mem_filter.mpr ⟨hk,works_complete (List.pairwise_append.mp ds).1⟩
  have mask := of_decide_eq_true (List.all_eq_true.mp mask_table k hl)
  have bit := allow_true pos (freshBit cap freshq) ds
  rw [mask] at bit
  by_cases a : k=k₁
  · subst k
    have eq : q=698 := by
      rw [show expected k₁=2^698 by decide,Nat.testBit_two_pow] at bit
      exact (of_decide_eq_true bit).symm
    subst q
    left
    apply p.trans
    apply perm_ext (by decide) (by decide)
    intro z
    simp [base,k₁,first,or_comm,or_left_comm,or_assoc]
  · by_cases b : k=k₂
    · subst k
      have eq : q=658 := by
        rw [show expected k₂=2^658 by decide,Nat.testBit_two_pow] at bit
        exact (of_decide_eq_true bit).symm
      subst q
      right
      apply p.trans
      apply perm_ext (by decide) (by decide)
      intro z
      simp [base,k₂,second,or_comm,or_left_comm,or_assoc]
    · simp [expected,a,b] at bit

private theorem transport {A B : List Nat} (p : A.Perm B) (hb : Good B) : Good A := by
  rcases hb with ⟨nd,len,pos,hm,cap,over,ds⟩
  have cont : A.contains=B.contains := by
    funext z
    cases ea : A.contains z <;> cases eb : B.contains z <;> try rfl
    · have := p.mem_iff.mpr (List.contains_iff_mem.mp eb)
      simp_all
    · have := p.mem_iff.mp (List.contains_iff_mem.mp ea)
      simp_all
  exact ⟨p.nodup_iff.mpr nd,p.length_eq.trans len,fun a h => pos a (p.mem_iff.mp h),
    p.mem_iff.mpr hm,fun a h => cap a (p.mem_iff.mp h),by rwa [cont],(sums_perm p).nodup_iff.mpr ds⟩

theorem first_good : Good first := by
  refine ⟨by decide,by decide,?_,by decide,?_,by decide,Class718.works_sound (by decide)⟩
  all_goals intro a h; simp [first] at h; omega
theorem second_good : Good second := by
  refine ⟨by decide,by decide,?_,by decide,?_,by decide,Class718.works_sound (by decide)⟩
  all_goals intro a h; simp [second] at h; omega

/-- Classification up to permutation, for arbitrary enumerations of the set. -/
theorem seven_two_iff (A : List Nat) : Good A ↔ A.Perm first ∨ A.Perm second := by
  constructor
  · exact complete
  · rintro (h|h)
    · exact transport h first_good
    · exact transport h second_good

#print axioms census
#print axioms mask_table
#print axioms first_good
#print axioms second_good
#print axioms seven_two_iff
end SevenProof.TwoSolutions
