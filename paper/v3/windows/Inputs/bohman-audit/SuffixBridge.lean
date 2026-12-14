import Mathlib.Data.Nat.Notation

namespace BohmanAudit

def suffix : List Int → List Int
  | [] => []
  | x::xs => (x+xs.sum)::suffix xs

def prefixCoeffs (c : Int) : List Int → List Int
  | [] => []
  | x::xs => (c+x)::prefixCoeffs (c+x) xs

def increments (c : Int) : List Int → List Int
  | [] => []
  | x::xs => (x-c)::increments x xs

def dot : List Int → List Int → Int
  | a::as, b::bs => a*b+dot as bs
  | _, _ => 0

def step (x : Int) := x = -1 ∨ x = 0 ∨ x = 1

def smooth (c : Int) : List Int → Prop
  | [] => True
  | x::xs => -1 ≤ x-c ∧ x-c ≤ 1 ∧ smooth x xs

theorem inverse_left (c : Int) (e : List Int) : increments c (prefixCoeffs c e)=e := by
  induction e generalizing c with
  | nil => rfl
  | cons x xs ih => simp [increments,prefixCoeffs,ih] <;> omega

theorem inverse_right (c : Int) (v : List Int) : prefixCoeffs c (increments c v)=v := by
  induction v generalizing c with
  | nil => rfl
  | cons x xs ih =>
    simp only [increments,prefixCoeffs,show c+(x-c)=x by omega,ih]

theorem smooth_iff (c : Int) (v : List Int) :
    smooth c v ↔ ∀ x∈increments c v, step x := by
  induction v generalizing c with
  | nil => simp [smooth,increments]
  | cons x xs ih =>
    change (-1 ≤ x-c ∧ x-c ≤ 1 ∧ smooth x xs) ↔ ∀ z∈(x-c)::increments x xs, step z
    rw [List.forall_mem_cons,← ih x]
    have bound : (-1 ≤ x-c ∧ x-c ≤ 1) ↔ step (x-c) := by unfold step; omega
    rw [← and_assoc,bound]

theorem nonzero_iff (e : List Int) :
    (∃ x∈prefixCoeffs 0 e, x≠0) ↔ ∃ x∈e, x≠0 := by
  induction e with
  | nil => simp [prefixCoeffs]
  | cons x xs ih =>
    by_cases h : x=0
    · subst x; simpa [prefixCoeffs] using ih
    · constructor <;> intro _ <;> exact ⟨x,by simp [prefixCoeffs],h⟩

theorem dot_prefix (e d : List Int) (c : Int) (len : e.length=d.length) :
    dot (prefixCoeffs c e) d = dot e (suffix d) + c*d.sum := by
  induction e generalizing d c with
  | nil => cases d <;> simp_all [dot,prefixCoeffs,suffix]
  | cons x xs ih =>
    cases d with
    | nil => simp at len
    | cons a ds =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [prefixCoeffs,dot,suffix,List.sum_cons,ih ds (c+x) len]
      simp only [Int.add_mul,Int.mul_add]
      omega

theorem suffix_dot (e d : List Int) (len : e.length=d.length) :
    dot e (suffix d) = dot (prefixCoeffs 0 e) d := by
  simpa using (dot_prefix e d 0 len).symm

@[simp] theorem prefix_length (c : Int) (e : List Int) :
    (prefixCoeffs c e).length=e.length := by
  induction e generalizing c with
  | nil => rfl
  | cons x xs ih => simp [prefixCoeffs,ih]

theorem relation_iff (d : List Int) (t : Int) :
    (∃ e : List Int, e.length=d.length ∧ (∀ x∈e, step x) ∧
      (∃ x∈e, x≠0) ∧ dot e (suffix d)=t) ↔
    (∃ v : List Int, v.length=d.length ∧ smooth 0 v ∧
      (∃ x∈v, x≠0) ∧ dot v d=t) := by
  constructor
  · rintro ⟨e,len,steps,nz,eq⟩
    refine ⟨prefixCoeffs 0 e,by simpa using len,?_,(nonzero_iff e).mpr nz,?_⟩
    · rw [smooth_iff,inverse_left]; exact steps
    · rwa [← suffix_dot e d len]
  · rintro ⟨v,len,sm,nz,eq⟩
    let e := increments 0 v
    have inv : prefixCoeffs 0 e=v := inverse_right 0 v
    have le : e.length=d.length := by rw [← prefix_length 0 e,inv,len]
    refine ⟨e,le,(smooth_iff 0 v).mp sm,(nonzero_iff e).mp (inv.symm ▸ nz),?_⟩
    rwa [suffix_dot _ _ le,inv]

def deltas (u : Nat → Int) (a : Nat) : Nat → List Int
  | 0 => []
  | n+1 => (u (a+1)-u a)::deltas u (a+1) n
def rowFrom (u : Nat → Int) (a top : Nat) : Nat → List Int
  | 0 => []
  | n+1 => (u top-u a)::rowFrom u (a+1) top n

theorem telescope (u : Nat → Int) (a n : Nat) :
    (deltas u a n).sum=u (a+n)-u a := by
  induction n generalizing a with
  | zero => simp [deltas]
  | succ n ih =>
    simp only [deltas,List.sum_cons,ih,show a+1+n=a+(n+1) by omega]
    omega

theorem row_indices (u : Nat → Int) (a n : Nat) :
    suffix (deltas u a n)=rowFrom u a (a+n) n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [deltas,suffix,rowFrom,telescope,ih,show a+1+n=a+(n+1) by omega]
    congr 1
    omega

#print axioms row_indices
#print axioms relation_iff
#print axioms suffix_dot
#print axioms inverse_left
#print axioms inverse_right
#print axioms smooth_iff
#print axioms nonzero_iff
end BohmanAudit
