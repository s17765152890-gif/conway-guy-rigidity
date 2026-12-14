import ConwayGuy
namespace JungEntry
open ConwayGuy

/-- Henry Chan Jung, Section 2. K m is the triangular number T_(m+3). -/
def K (m : Nat) := (m+3)*(m+4)/2
def delta (m : Nat) := cgU (K m)-24
def y (n m : Nat) := cgU n-2+delta m
def benchmark (n : Nat) := 2*cgU n-cgU (n-1)-cgU (n-2)
def W (n : Nat) : Int := (cgU n : Int)-cgU (n-1)-cgU (n-2)

theorem triangular (m : Nat) : triStart (m+5)=K m+2 := by
  simp [triStart,K,Nat.mul_comm]

theorem next (m : Nat) : K (m+1)=K m+(m+4) := by
  have h := triStart_succ (m+5) (by omega)
  rw [triangular,triangular] at h
  omega

theorem base (m : Nat) : 6≤K m := by
  induction m with
  | zero => decide
  | succ m ih => rw [next]; omega

theorem pointers (m : Nat) :
    let k := K (m+1)
    cgP (k+1)=K m ∧ cgP (k+2)=K m ∧ cgP (k+3)=K m+1 := by
  let k := K (m+1)
  have hk : k=K m+(m+4) := next m
  have u := triangular m
  have v : triStart (m+6)=k+2 := triangular (m+1)
  have z := triStart_succ (m+6) (by omega)
  have r (j s : Nat) (j2 : 2≤j) (s2 : 2≤s)
      (l : triStart s≤j) (h : j<triStart (s+1)) : cgR j=s := by
    have := (cgR_ge_iff j2 s2).mpr l
    have := cgR_ge_iff j2 (show 2≤s+1 by omega)
    omega
  have v1 : triStart (m+5+1)=k+2 := v
  have r1 := r (k+1) (m+5) (by omega) (by omega) (by omega) (by omega)
  have r2 := r (k+2) (m+6) (by omega) (by omega) (by omega) (by omega)
  have r3 := r (k+3) (m+6) (by omega) (by omega) (by omega) (by omega)
  change cgP (k+1)=_ ∧ cgP (k+2)=_ ∧ cgP (k+3)=_
  unfold cgP
  omega

theorem back {n : Nat} (h : 3≤n) : cgP n≤n-3 := by
  have := (cgR_ge_iff (by omega : 2≤n) (by decide : 2≤3)).mpr (by change 3≤n; omega)
  unfold cgP; omega

theorem growth (n : Nat) : 3*cgU n≤2*cgU (n+1) := by
  induction n using Nat.strongRecOn with
  | ind n ind =>
    cases n with
    | zero => decide
    | succ n =>
    have ih := ind n (by omega)
    by_cases h : n=0
    · subst n; decide
    have recu := cgU_rec_add (by omega : 2≤n+2)
    rw [show n+2-1=n+1 by omega] at recu
    have bound := back (by omega : 3≤n+2)
    have := cgU_mono (by omega : cgP (n+2)≤n-1)
    have prev := cgU_rec_add (by omega : 2≤n+1)
    rw [Nat.add_sub_cancel] at prev
    have prev2 : 3*cgU (n-1)≤2*cgU n := by
      have hh := ind (n-1) (by omega)
      rwa [show n-1+1=n by omega] at hh
    change 3*cgU (n+1)≤2*cgU (n+2)
    omega

theorem wmono {i j : Nat} (h : 3≤i) (le : i≤j) : W i≤W j := by

  induction le with
  | refl => omega
  | @step j hj ih =>
    have lower : 3≤j := Nat.le_trans h hj
    have recu := cgU_rec_add (by omega : 2≤j+1)
    rw [Nat.add_sub_cancel] at recu
    have := cgU_mono (show cgP (j+1)≤j-2 by have := back (by omega : 3≤j+1); omega)
    change W i≤W (j+1)
    unfold W at *
    rw [Nat.add_sub_cancel,show j+1-2=j-1 by omega]
    omega

theorem thresholds (m : Nat) :
    let k := K (m+1)
    W (k+2) ≤ (cgU k : Int)-48 ∧ (cgU k : Int)<W (k+3) := by
  let k := K (m+1)
  let a := K m
  have hk : k=a+(m+4) := next m
  have ha : 6≤a := base m
  have la := cgU_mono ha
  have six : cgU 6=24 := by decide
  have g0 := growth a
  have g1 := growth (a+1)
  have g2 := growth (a+2)
  have g3 := growth (a+3)
  change 3*cgU (a+1)≤2*cgU (a+2) at g1
  change 3*cgU (a+2)≤2*cgU (a+3) at g2
  change 3*cgU (a+3)≤2*cgU (a+4) at g3
  have := cgU_mono (by omega : a+4≤k)
  have big : cgU (a+1)+2*cgU a<cgU k := by omega
  have ptr : cgP (k+1)=a ∧ cgP (k+2)=a ∧ cgP (k+3)=a+1 := pointers m
  have e1 := cgU_rec_add (by omega : 2≤k+1)
  have e2 := cgU_rec_add (by omega : 2≤k+2)
  have e3 := cgU_rec_add (by omega : 2≤k+3)
  rw [ptr.1,Nat.add_sub_cancel] at e1
  rw [ptr.2.1,show k+2-1=k+1 by omega] at e2
  rw [ptr.2.2,show k+3-1=k+2 by omega] at e3
  change W (k+2) ≤ (cgU k : Int)-48 ∧ (cgU k : Int)<W (k+3)
  unfold W
  rw [show k+2-1=k+1 by omega,Nat.add_sub_cancel,show k+3-1=k+2 by omega,
    show k+3-2=k+1 by omega]
  omega

/-- Jung's height-entry law. The threshold concerns height only. -/
theorem entry_iff {m n : Nat} (hm : 1≤m) (hn : 3≤n) :
    y n m < benchmark n ↔ K m+3≤n := by
  have ku := cgU_mono (base m)
  have six : cgU 6=24 := by decide
  have nu := cgU_mono hn
  have three : cgU 3=4 := by decide
  have test : y n m < benchmark n ↔ (cgU (K m) : Int)-26 < W n := by
    unfold y benchmark delta W
    omega
  rw [test]
  cases m with
  | zero => omega
  | succ m =>
    have lim := thresholds m
    have := base (m+1)
    by_cases e : K (m+1)+3≤n
    · have := wmono (by omega : 3≤K (m+1)+3) e
      omega
    · have := wmono hn (by omega : n≤K (m+1)+2)
      omega

#print axioms thresholds
#print axioms entry_iff
end JungEntry
