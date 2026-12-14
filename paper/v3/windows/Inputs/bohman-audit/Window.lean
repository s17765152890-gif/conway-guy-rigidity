import ConwayGuy
namespace BohmanWindow
open ConwayGuy

def start (k : Nat) := triStart (k+1)
def b (i : Nat) := if i<2 then 0 else cgR i-1
def g (i : Nat) := i-b i
def T (k : Nat) := k*(k+1)/2

theorem start_succ {k : Nat} (h : 1≤k) : start (k+1)=start k+k := by
  simpa [start] using triStart_succ (k+1) (by omega)
theorem start_formula {k : Nat} (h : 1≤k) : start k=T (k-1)+2 := by
  simp [start,triStart,T,show k-1+1=k by omega,Nat.mul_comm]
theorem start_lower {k : Nat} (h : 1≤k) : k+1≤start k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k=0
    · subst k; decide
    · rw [start_succ (by omega)]
      have := ih (by omega); omega

theorem block {k i : Nat} (hk : 1≤k) :
    b i=k ↔ start k≤i ∧ i<start (k+1) := by
  by_cases hi : 2≤i
  · have a := cgR_ge_iff (n:=i) (s:=k+1) hi (by omega)
    have z := cgR_ge_iff (n:=i) (s:=k+1+1) hi (by omega)
    change (k+1≤cgR i ↔ start k≤i) at a
    change (k+1+1≤cgR i ↔ start (k+1)≤i) at z
    simp only [b,if_neg (by omega : ¬i<2)]
    omega
  · have := start_lower hk
    simp [b,show i<2 by omega,show ¬ start k≤i by omega,show 0≠k by omega]

theorem triangular_block {k i : Nat} (hk : 1≤k) :
    b i=k ↔ T (k-1)+2≤i ∧ i≤T k+1 := by
  rw [block hk,start_formula hk,start_formula (by omega : 1≤k+1)]
  simp; omega

theorem one : b 1=0 ∧ g 1=1 := by decide

theorem bounds {i : Nat} (h : 2≤i) : 1≤b i ∧ b i<i := by
  have := cgR_ge_two h
  have := cgR_le h
  simp [b,show ¬i<2 by omega]; omega

theorem step {i : Nat} (h : 1≤i) :
    b i≤b (i+1) ∧ b (i+1)≤b i+1 ∧ g i≤g (i+1) ∧ g (i+1)≤g i+1 := by
  by_cases e : i=1
  · subst i; decide
  · have hi : 2≤i := by omega
    have hmono : cgR i ≤ cgR (i+1) := cgR_mono hi (Nat.le_succ i)
    have := cgR_succ_le hi
    have := cgR_le hi
    have := cgR_ge_two hi
    simp only [g,b,if_neg (by omega : ¬i<2),if_neg (by omega : ¬i+1<2)]
    omega

theorem mono {a z : Nat} (h : a≤z) : g a≤g z := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    by_cases e : j=0
    · subst j; exact Nat.le_trans ih (by decide)
    · exact Nat.le_trans ih (step (by omega : 1≤j)).2.2.1

theorem plateau {i : Nat} (hi : 1≤i) :
    g (i+1)=g i ↔ b (i+1)=b i+1 := by
  by_cases e : i=1
  · subst i; decide
  · have := bounds (by omega : 2≤i)
    have := bounds (by omega : 2≤i+1)
    unfold g; omega

theorem below {i : Nat} (hi : 2≤i) : b (g i)<b i := by
  let k:=b i
  have hk : 1≤k := (bounds hi).1
  have h := (block hk).mp (show b i=k from rfl)
  rw [start_succ hk] at h
  have := start_lower hk
  have small : g i<start k := by change i-k<_; omega
  by_cases hg : 2≤g i
  · have ar := cgR_ge_iff (n:=g i) (s:=k+1) hg (by omega)
    change (k+1≤cgR (g i) ↔ start k≤g i) at ar
    change b (g i)<k
    simp only [b,if_neg (by omega : ¬g i<2)]
    omega
  · change b (g i)<k
    simp only [b,if_pos (by omega : g i<2)]
    omega

def cap (s : Nat) := start (s+4)
def lastAt (s : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if g (i+1)≤s then i+1 else lastAt s i

theorem last_spec (s n : Nat) : g (lastAt s n)≤s := by
  induction n with
  | zero => change 0≤s; omega
  | succ i ih => simp only [lastAt]; split <;> assumption

theorem le_last {s i n : Nat} (hi : i≤n) (hs : g i≤s) : i≤lastAt s n := by
  induction n with
  | zero => simpa [lastAt] using hi
  | succ n ih =>
    simp only [lastAt]; split
    · exact hi
    · next h =>
        apply ih
        by_cases e : i=n+1
        · subst i; contradiction
        · omega

def c (s : Nat) := lastAt s (cap s)
theorem cap_above (s : Nat) : s<g (cap s) := by
  have hk : 1≤s+4 := by omega
  have eq : b (cap s)=s+4 := (block hk).mpr ⟨Nat.le_refl _,by
    change start (s+4)<start ((s+4)+1); rw [start_succ hk]; omega⟩
  have h := start_lower (by omega : 1≤s+3)
  have next := start_succ (by omega : 1≤s+3)
  change start (s+4)=start (s+3)+(s+3) at next
  unfold g; rw [eq]; change s<start (s+4)-(s+4); omega

theorem max_iff {i s : Nat} : i≤c s ↔ g i≤s := by
  constructor
  · intro h
    exact Nat.le_trans (mono h) (last_spec _ _)
  · intro h
    apply le_last (hs := h)
    by_cases e : i≤cap s
    · exact e
    · have := mono (show cap s≤i by omega)
      have := cap_above s
      omega
theorem endpoint {s a : Nat} (h : g a≤s) (hn : s<g (a+1)) : c s=a := by
  have := max_iff.mpr h
  have e : ¬a+1≤c s := fun u => (Nat.not_le_of_lt hn) (max_iff.mp u)
  omega

/-- At each transition into block k+1 (k ≥ 2), the inverse window jumps by two. -/
theorem double_jump {k : Nat} (hk : 2 ≤ k) :
    let i := start (k+1)
    c (g i - 1) = i-2 ∧ c (g i) = i := by
  let i := start (k+1)
  change c (g i-1)=i-2 ∧ c (g i)=i
  have hi : i=start k+k := start_succ (by omega)
  have hlow := start_lower (by omega : 1≤k)
  have hnext := start_succ (by omega : 1≤k+1)
  have bk : b i=k+1 :=
    (block (by omega : 1≤k+1)).mpr ⟨Nat.le_refl _,by dsimp [i]; omega⟩
  have ba : b (i+1)=k+1 :=
    (block (by omega : 1≤k+1)).mpr (by change i≤i+1 ∧ i+1<_; dsimp [i] at *; omega)
  have bp : b (i-1)=k :=
    (block (by omega : 1≤k)).mpr (by change _ ∧ i-1<i; omega)
  have bpp : b (i-2)=k :=
    (block (by omega : 1≤k)).mpr (by change _ ∧ i-2<i; omega)
  constructor
  · apply endpoint
    · simp only [g,bpp,bk]; omega
    · rw [show i-2+1=i-1 by omega]
      simp only [g,bp,bk]; omega
  · apply endpoint (Nat.le_refl _)
    simp only [g,ba,bk]; omega

#print axioms double_jump
#print axioms below
end BohmanWindow
