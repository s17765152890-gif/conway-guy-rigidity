import ConwayGuy
namespace DigitTransfer
open ConwayGuy

/-- Both totals are exact. A skipped index has digit zero. -/
inductive Rep (u : Nat → Nat) : Nat → Nat → Nat → Prop
| nil : Rep u 0 0 0
| step {i q t d : Nat} : Rep u i q t → d≤2 → (i=0 ∨ i=2 → d=0) →
    Rep u (i+1) (q+d*u i) (t+d)

variable {u : Nat → Nat} {i q t n : Nat}

theorem peel (h : Rep u (i+1) q t) :
    ∃ a b d, Rep u i a b ∧ d≤2 ∧ q=a+d*u i ∧ t=b+d := by
  cases h with
  | @step _ a b d prev lim _ => exact ⟨a,b,d,prev,lim,rfl,rfl⟩

theorem pad (h : Rep u i q t) (le : i≤n) : Rep u n q t := by
  induction le with
  | refl => exact h
  | step _ ih => simpa using Rep.step (d:=0) ih (by decide) (by simp)

theorem trim (le : i≤n) (large : ∀ j, i≤j → q<u j)
    (h : Rep u n q t) : Rep u i q t := by
  induction n with
  | zero => rw [show i=0 by omega]; exact h
  | succ k ih =>
    by_cases e : i=k+1
    · rw [e]; exact h
    obtain ⟨a,b,d,prev,lim,eq,cnt⟩ := peel h
    have big := large k (by omega)
    have dz : d=0 := by
      by_cases pos : 1≤d
      · have := Nat.mul_le_mul_right (u k) pos
        rw [Nat.one_mul] at this
        omega
      · omega
    subst d
    simp at eq cnt
    apply ih (by omega)
    rwa [eq,cnt]

/-- The shorter domain is [0,n), the longer [0,n+1). -/
theorem transfer (mi : 3≤i) (lt : i<n) (small : q<u i)
    (cut : ∀ j, i<j → q+u i<u j) :
    Rep u (n+1) (q+u i) (t+1) ↔ Rep u n q t ∨ Rep u i (q+u i) (t+1) := by
  constructor
  · intro h
    obtain ⟨a,b,d,pr,lim,eq,cnt⟩ := peel (trim (Nat.succ_le_succ (Nat.le_of_lt lt)) cut h)
    have casesD : d=0 ∨ d=1 ∨ d=2 := by omega
    rcases casesD with rfl|rfl|rfl
    · right
      simp at eq cnt
      rwa [eq,cnt]
    · left
      rw [Nat.one_mul] at eq
      have ea : q=a := by omega
      have eb : t=b := by omega
      rw [ea,eb]
      exact pad pr (by omega)
    · rw [Nat.two_mul] at eq
      omega
  · rintro (old|fresh)
    · have short := trim (Nat.le_of_lt lt) (fun j hj => by
        by_cases e : i=j
        · rwa [← e]
        · have := cut j (by omega); omega) old
      have add := Rep.step (d:=1) short (by decide) (by omega)
      rw [Nat.one_mul] at add
      exact pad add (by omega)
    · exact pad fresh (by omega)

def prefixSum (u : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => prefixSum u k + u k

def Q (n d : Nat) := (prefixSum cgU n : Int)-cgU n-2*(d:Int)

theorem increment (n d : Nat) (hn : 1≤n) :
    Q (n+1) d=Q n d+cgU (cgP (n+1)) := by
  have recu := cgU_rec_add (by omega : 2≤n+1)
  rw [Nat.add_sub_cancel] at recu
  unfold Q
  rw [prefixSum]; omega

#print axioms transfer
#print axioms increment
/-- Exact two-level split. The one-copy alternative uses the complement of
the lower digits, expressed separately by the reflection theorem. -/
theorem two_levels {a b : Nat} (ha : 3≤i) (hb : i+1<n)
    (h1 : a=u i) (h2 : b=u (i+1)) (big : q+a<b)
    (cut : ∀ j, i+1<j → q+a+b<u j) (ab : a≤b) :
    Rep u (n+1) (q+a+b) (t+2) ↔
      Rep u n (q+a) (t+1) ∨ Rep u i (q+a+b) (t+2) ∨
      Rep u i (q+b) (t+1) ∨ Rep u i (q+(b-a)) t := by
  subst a b
  rw [transfer (by omega : 3≤i+1) hb big cut (t:=t+1)]
  apply or_congr Iff.rfl
  constructor
  · intro h
    obtain ⟨v,c,d,pr,lim,eq,cnt⟩ := peel h
    have casesD : d=0 ∨ d=1 ∨ d=2 := by omega
    rcases casesD with rfl|rfl|rfl
    · left; simp at eq cnt; rwa [eq,cnt]
    · right; left
      rw [Nat.one_mul] at eq
      rwa [show q+u (i+1)=v by omega,show t+1=c by omega]
    · right; right
      rw [Nat.two_mul] at eq
      rwa [show q+(u (i+1)-u i)=v by omega,show t=c by omega]
  · rintro (h|h|h)
    · exact pad h (by omega)
    · have e := Rep.step (d:=1) h (by decide) (by omega)
      rw [Nat.one_mul,show q+u (i+1)+u i=q+u i+u (i+1) by omega] at e
      exact e
    · have e := Rep.step (d:=2) h (by decide) (by omega)
      rw [Nat.two_mul,show q+(u (i+1)-u i)+(u i+u i)=q+u i+u (i+1) by omega] at e
      exact e

def mass (u : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => mass u j + if j=0 ∨ j=2 then 0 else u j

def slots : Nat → Nat
  | 0 => 0
  | j+1 => slots j + if j=0 ∨ j=2 then 0 else 1

theorem reflect (h : Rep u n q t) :
    ∃ v c, Rep u n v c ∧ q+v=2*mass u n ∧ t+c=2*slots n := by
  induction h with
  | nil => exact ⟨0,0,.nil,rfl,rfl⟩
  | @step j a b d _ lim excluded ih =>
    obtain ⟨v,c,pr,eq,cnt⟩ := ih
    by_cases skip : j=0 ∨ j=2
    · refine ⟨v,c,pad pr (by omega),?_,?_⟩ <;> simp [mass,slots,skip,excluded skip,eq,cnt]
    · refine ⟨_,_,Rep.step (d:=2-d) pr (by omega) (fun h => False.elim (skip h)),?_,?_⟩
      · have prod : d*u j+(2-d)*u j=2*u j := by
          rw [← Nat.add_mul,show d+(2-d)=2 by omega]
        rw [mass,if_neg skip]; omega
      · rw [slots,if_neg skip]; omega

#print axioms two_levels
#print axioms reflect
/-- At L+3, after the inherited branch, the new alternatives are
a reflected fixed defect and a smaller triangular target. -/
theorem normalize {k r h a b x d : Nat}
    (hk : 3≤k) (hr : 3≤r) (kh : k=h+r) (hh : 4≤h)
    (a0 : a=u k) (b0 : b=u (k+1)) (recU : b+d=2*a)
    (hm : mass u k=a+mass u h+x-50) (sumOK : 50≤mass u h)
    (slotsK : slots k=k-2)
    (q0 : q+a=mass u k+d+x)
    (large : q+a<b) (lt : k+1<n)
    (cut : ∀ j, k+1<j → q+a+b<u j) :
    Rep u (n+1) (q+a+b) (k+r+1) ↔
      Rep u n (q+a) (k+r) ∨
      Rep u k (mass u h-50) (h-4) ∨
      Rep u k (mass u k+x) (k+r-1) := by
  have eq := two_levels (u:=u) (q:=q) (t:=k+r-1) hk lt a0 b0 large cut (by omega)
  rw [show k+r-1+2=k+r+1 by omega,show k+r-1+1=k+r by omega] at eq
  rw [eq,show q+(b-a)=mass u k+x by omega]
  apply or_congr Iff.rfl
  constructor
  · rintro (bad|one|two)
    · obtain ⟨v,c,_,hv,_⟩ := reflect bad
      omega
    · obtain ⟨v,c,hv,e,f⟩ := reflect one
      left
      rwa [show mass u h-50=v by omega,show h-4=c by omega]
    · exact Or.inr two
  · rintro (one|two)
    · obtain ⟨v,c,hv,e,f⟩ := reflect one
      right; left
      rwa [show q+b=v by omega,show k+r=c by omega]
    · exact Or.inr (Or.inr two)

#print axioms normalize
end DigitTransfer
