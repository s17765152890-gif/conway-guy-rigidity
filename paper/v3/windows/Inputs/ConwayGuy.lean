import Lab

namespace ConwayGuy

/-!
# All-n Tail Extension Dichotomy and Lunnon-Type Coverage for Conway–Guy Sets

This file proves, uniformly for all `n ≥ 5` without brute-force enumeration:
1. `swap_3d_to_d`: a universal `{2d, 3d} ↦ {d, 2d}` swap lemma preserving distinct subset
   sums for any core `C`.
2. `cg_coverage`: a self-contained Lean 4 formalization of the Lunnon-type (1988, Theorem 3.9)
   exact inductive coverage of bias-`k` signed subset sums of the Conway–Guy sequence
   `u_0, ..., u_m` for all `m` and `k ≤ m + 1`.
3. `band1_forbidden` and `band2_forbidden`: the resulting double forbidden bands
   `[1, a_1 - a_0 - 1]` and `[a_1 + 1, a_0 + a_1 - 1]` inside the subset-sum difference set
   of the top `(n - 2)` tail `C_{n-2}` (following from Lunnon 1988, Theorem 3.9).
4. `tail_rigidity_dichotomy`, `tail_unique_non_step`, and `tail_twin_exists`: for every `n ≥ 5`,
   any distinct-subset-sum extension `y :: x :: cgTail n` (`0 < x < y < a_0 + a_1`, hence
   `x, y ∉ C_{n-2}`) is either `(a_0, a_1)`, or occurs at a triangular step `p(n) = p(n - 1)`
   (`n ∈ {5, 8, 12, 17, 23, ...}`) with `(x, y) = (a_1 - a_0, a_0)`, where the twin always exists
   whenever `S_n` is sum-distinct.
-/

/-! ## Part 1: Universal `{2d, 3d} ↦ {d, 2d}` Swap Lemma -/

private theorem mem_sums_keep {a u : Nat} {t : List Nat} (h : u ∈ sums t) :
    u ∈ sums (a :: t) :=
  List.mem_append_left _ h

private theorem mem_sums_take {a u : Nat} {t : List Nat} (h : u ∈ sums t) :
    u + a ∈ sums (a :: t) :=
  List.mem_append_right _ (List.mem_map.mpr ⟨u, h, rfl⟩)

private theorem nodup_cons_no_diff {a : Nat} {t : List Nat} (h : (sums (a :: t)).Nodup)
    {u v : Nat} (hu : u ∈ sums t) (hv : v ∈ sums t) : u ≠ v + a :=
  (List.pairwise_append.mp h).2.2 u hu _ (List.mem_map.mpr ⟨v, hv, rfl⟩)

private theorem nodup_cons_of_no_diff {a : Nat} {t : List Nat} (ht : (sums t).Nodup)
    (hdiff : ∀ u ∈ sums t, ∀ v ∈ sums t, u ≠ v + a) : (sums (a :: t)).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨ht, List.pairwise_map.mpr (ht.imp (by intro x y hne heq; apply hne; omega)), ?_⟩
  intro u hu z hz heq
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
  exact hdiff u hu v hv heq

/-- If `C ∪ {2d, 3d}` has distinct subset sums, then so does `C ∪ {d, 2d}`. -/
theorem swap_3d_to_d {C : List Nat} {d : Nat}
    (h : (sums ((3 * d) :: (2 * d) :: C)).Nodup) :
    (sums ((2 * d) :: d :: C)).Nodup := by
  have h2d : (sums ((2 * d) :: C)).Nodup := (List.pairwise_append.mp h).1
  have hC : (sums C).Nodup := (List.pairwise_append.mp h2d).1
  have no_d : ∀ u ∈ sums C, ∀ v ∈ sums C, u ≠ v + d := by
    intro u hu v hv eq
    exact nodup_cons_no_diff h (mem_sums_take hu) (mem_sums_keep hv) (by omega)
  have no_2d : ∀ u ∈ sums C, ∀ v ∈ sums C, u ≠ v + 2 * d :=
    fun u hu v hv => nodup_cons_no_diff h2d hu hv
  have no_3d : ∀ u ∈ sums C, ∀ v ∈ sums C, u ≠ v + 3 * d :=
    fun u hu v hv => nodup_cons_no_diff h (mem_sums_keep hu) (mem_sums_keep hv)
  have hdC : (sums (d :: C)).Nodup := nodup_cons_of_no_diff hC no_d
  apply nodup_cons_of_no_diff hdC
  intro u hu v hv eq
  simp only [sums, List.mem_append, List.mem_map] at hu hv
  rcases hu with hu | ⟨p, hp, rfl⟩ <;> rcases hv with hv | ⟨q, hq, rfl⟩
  · exact no_2d u hu v hv eq
  · exact no_3d u hu q hq (by omega)
  · exact no_d p hp v hv (by omega)
  · exact no_2d p hp q hq (by omega)

/-! ## Part 2: Conway–Guy Sequence and Triangular Recurrence Index -/

/-- Triangular threshold `T(s) = (s - 1) * (s - 2) / 2 + 2` for `s ≥ 2`. -/
def triStart (s : Nat) : Nat := (s - 1) * (s - 2) / 2 + 2

theorem triStart_succ (s : Nat) (hs : 2 ≤ s) :
    triStart (s + 1) = triStart s + (s - 1) := by
  cases s with
  | zero => omega
  | succ s' =>
    cases s' with
    | zero => omega
    | succ k =>
      have e1 : k + 1 + 1 + 1 - 1 = k + 2 := by omega
      have e2 : k + 1 + 1 + 1 - 2 = k + 1 := by omega
      have e3 : k + 1 + 1 - 1 = k + 1 := by omega
      have e4 : k + 1 + 1 - 2 = k := by omega
      simp only [triStart, e1, e2, e3, e4]
      have h1 : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
        simp [Nat.add_mul, Nat.mul_add]
        omega
      rw [h1]
      omega

/-- Auxiliary search for `cgR n`: largest `s ≤ fuel` with `triStart s ≤ n`. -/
def cgRAux (n : Nat) : Nat → Nat
  | 0 => 2
  | s + 1 => if triStart (s + 1) ≤ n then s + 1 else cgRAux n s

/-- The Conway–Guy step lag `r(n) = 1 + round(sqrt(2 * (n - 1)))` for `n ≥ 2`. -/
def cgR (n : Nat) : Nat := cgRAux n (n + 2)

theorem triStart_mono {a b : Nat} (h : a ≤ b) : triStart a ≤ triStart b := by
  simp only [triStart]
  have : (a - 1) * (a - 2) ≤ (b - 1) * (b - 2) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem triStart_two : triStart 2 = 2 := by decide

theorem triStart_gt_of_gt (n : Nat) : n < triStart (n + 3) := by
  have e1 : n + 3 - 1 = n + 2 := by omega
  have e2 : n + 3 - 2 = n + 1 := by omega
  simp only [triStart, e1, e2]
  have h : (n + 2) * (n + 1) = n * n + 3 * n + 2 := by
    simp [Nat.mul_add, Nat.add_mul]
    omega
  rw [h]
  omega

private theorem cgRAux_ge {n k s : Nat} (hs : 2 ≤ s) (hsk : s ≤ k) (ht : triStart s ≤ n) :
    s ≤ cgRAux n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [cgRAux]
    split
    · omega
    · next hnot =>
      have hne : s ≠ k + 1 := fun h => hnot (h ▸ ht)
      exact ih (by omega)

private theorem cgRAux_spec_le {n k : Nat} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    2 ≤ cgRAux n k ∧ triStart (cgRAux n k) ≤ n := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [cgRAux]
    split
    · next hle =>
      by_cases h1 : k + 1 = 1
      · omega
      · exact ⟨by omega, hle⟩
    · next hnot =>
      by_cases hk2 : 2 ≤ k
      · exact ih hk2
      · have hk1 : k = 1 := by omega
        subst hk1
        have : triStart 2 ≤ n := by rw [triStart_two]; omega
        exact False.elim (hnot this)

private theorem cgRAux_lt_of_gt {n k s : Nat} (hn : 2 ≤ n) (hk : 2 ≤ k) (hs : n < triStart s) :
    cgRAux n k < s := by
  have ⟨_, hle⟩ := cgRAux_spec_le hn hk
  exact Decidable.byContradiction fun hge => by
    have : triStart s ≤ triStart (cgRAux n k) := triStart_mono (by omega)
    omega

theorem cgR_ge_two {n : Nat} (hn : 2 ≤ n) : 2 ≤ cgR n :=
  (cgRAux_spec_le hn (by omega)).1

theorem cgR_le {n : Nat} (hn : 2 ≤ n) : cgR n ≤ n := by
  unfold cgR
  by_cases h2 : n = 2
  · subst h2; decide
  · have hgt : n < triStart (n + 1) := by
      cases n with
      | zero => omega
      | succ m =>
        have e1 : m + 1 + 1 - 1 = m + 1 := by omega
        have e2 : m + 1 + 1 - 2 = m := by omega
        simp only [triStart, e1, e2]
        have hm : 2 ≤ m := by omega
        have hsq : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm
        have hexp : (m + 1) * m = m * m + m := by simp [Nat.add_mul]
        rw [hexp]
        omega
    have := cgRAux_lt_of_gt (k := n + 2) hn (by omega) hgt
    omega

theorem cgR_ge_iff {n s : Nat} (hn : 2 ≤ n) (hs : 2 ≤ s) :
    s ≤ cgR n ↔ triStart s ≤ n := by
  constructor
  · intro h
    exact Nat.le_trans (triStart_mono h) (cgRAux_spec_le hn (by omega)).2
  · intro ht
    have hle : s ≤ n + 2 := Decidable.byContradiction fun hgt => by
      have h1 : triStart (n + 3) ≤ triStart s := triStart_mono (by omega)
      have h2 := triStart_gt_of_gt n
      omega
    exact cgRAux_ge hs hle ht

/-- Recurrence pointer `p(n) = n - r(n)`. -/
def cgP (n : Nat) : Nat := n - cgR n

theorem cgP_lt {n : Nat} (hn : 2 ≤ n) : cgP n < n := by
  have := cgR_ge_two hn
  simp only [cgP]
  omega

theorem cgR_mono {a b : Nat} (ha : 2 ≤ a) (hab : a ≤ b) : cgR a ≤ cgR b := by
  have h2 := cgR_ge_two ha
  exact (cgR_ge_iff (by omega) h2).mpr (Nat.le_trans ((cgR_ge_iff ha h2).mp (Nat.le_refl _)) hab)

theorem cgR_succ_le {n : Nat} (hn : 2 ≤ n) : cgR (n + 1) ≤ cgR n + 1 :=
  Decidable.byContradiction fun hgt => by
    have hge2 := cgR_ge_two hn
    have hs : 2 ≤ cgR n + 2 := by omega
    have h1 : triStart (cgR n + 2) ≤ n + 1 :=
      (cgR_ge_iff (n := n + 1) (s := cgR n + 2) (by omega) hs).mp (by omega)
    have h2 : triStart (cgR n + 2) = triStart (cgR n + 1) + cgR n := by
      have := triStart_succ (cgR n + 1) (by omega)
      simpa using this
    have h3 : n < triStart (cgR n + 1) := Decidable.byContradiction fun hle => by
      have hge1 : cgR n + 1 ≤ cgR n :=
        (cgR_ge_iff (n := n) (s := cgR n + 1) hn (by omega)).mpr (by omega)
      omega
    omega

theorem cgP_mono_succ {n : Nat} (hn : 2 ≤ n) : cgP n ≤ cgP (n + 1) := by
  have h1 := cgR_succ_le hn
  have h2 := cgR_le hn
  simp only [cgP]
  omega

theorem cgP_mono {a b : Nat} (ha : 2 ≤ a) (hab : a ≤ b) : cgP a ≤ cgP b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m h ih => exact Nat.le_trans ih (cgP_mono_succ (Nat.le_trans ha h))

/-- Key two-line triangular shift lemma powering the all-`n` overlap inequality. -/
theorem cgR_shift {m k : Nat} (hk : 1 ≤ k) (hp : cgP (m + k + 1) < m) :
    k + 1 ≤ cgR (m + 1) := by
  have hmk : 2 ≤ m + k + 1 := by omega
  have hr : k + 2 ≤ cgR (m + k + 1) := by
    simp only [cgP] at hp
    have := cgR_le hmk
    omega
  have ht : triStart (k + 2) ≤ m + k + 1 := (cgR_ge_iff hmk (by omega)).mp hr
  have hstep : triStart (k + 2) = triStart (k + 1) + k := by
    have := triStart_succ (k + 1) (by omega)
    simpa using this
  have hm1 : 2 ≤ m + 1 := by
    have : 2 ≤ triStart (k + 1) := by simp [triStart]
    omega
  exact (cgR_ge_iff hm1 (by omega)).mpr (by omega)

theorem cgP_lt_imp_k_le {m k : Nat} (hk : 1 ≤ k) (hp : cgP (m + k + 1) < m) :
    k ≤ m := by
  have hr1 : k + 1 ≤ cgR (m + 1) := cgR_shift hk hp
  have hm1 : 2 ≤ m + 1 := by
    have ht : triStart (k + 2) ≤ m + k + 1 := (cgR_ge_iff (by omega) (by omega)).mp (by
      simp only [cgP] at hp
      have := cgR_le (n := m + k + 1) (by omega)
      omega)
    have hstep : triStart (k + 2) = triStart (k + 1) + k := by
      have := triStart_succ (k + 1) (by omega)
      simpa using this
    have : 2 ≤ triStart (k + 1) := by simp [triStart]
    omega
  have hle := cgR_le hm1
  omega

theorem cgP_shift_bound {m k : Nat} (hk : 1 ≤ k) (hp : cgP (m + k + 1) < m)
    (i : Nat) : cgP (m + 1 + i) ≤ m - k + i := by
  have hr1 : k + 1 ≤ cgR (m + 1) := cgR_shift hk hp
  have hkm : k ≤ m := cgP_lt_imp_k_le hk hp
  have hm1 : 2 ≤ m + 1 := by omega
  have hri : k + 1 ≤ cgR (m + 1 + i) := Nat.le_trans hr1 (cgR_mono hm1 (by omega))
  simp only [cgP]
  omega

/-- Structurally recursive Conway–Guy evaluator (so `cgU` reduces cleanly inside `decide`). -/
def cgUAux : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | _, 1 => 1
  | fuel + 1, n + 2 => 2 * cgUAux fuel (n + 1) - cgUAux fuel (cgP (n + 2))

/-- The Conway–Guy sequence `u_0 = 0, u_1 = 1, u_n = 2 u_{n-1} - u_{p(n)}`. -/
def cgU (n : Nat) : Nat := cgUAux (n + 1) n

private theorem cgUAux_indep : ∀ fuel₁ fuel₂ n, n < fuel₁ → n < fuel₂ →
    cgUAux fuel₁ n = cgUAux fuel₂ n := by
  intro fuel₁
  induction fuel₁ with
  | zero => intro _ _ h _; omega
  | succ f₁ ih =>
    intro fuel₂ n h₁ h₂
    cases fuel₂ with
    | zero => omega
    | succ f₂ =>
      cases n with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ k =>
          simp only [cgUAux]
          have hp : cgP (k + 2) < k + 2 := cgP_lt (by omega)
          rw [ih f₂ (k + 1) (by omega) (by omega),
              ih f₂ (cgP (k + 2)) (by omega) (by omega)]

theorem cgU_zero : cgU 0 = 0 := rfl
theorem cgU_one : cgU 1 = 1 := rfl

theorem cgU_rec_step (n : Nat) (hn : 2 ≤ n) :
    cgU n = 2 * cgU (n - 1) - cgU (cgP n) := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ k =>
      have e : k + 1 + 1 - 1 = k + 1 := by omega
      rw [e]
      simp only [cgU, cgUAux]
      have hp : cgP (k + 2) < k + 2 := cgP_lt (by omega)
      rw [cgUAux_indep (k + 2) (k + 1 + 1) (k + 1) (by omega) (by omega),
          cgUAux_indep (k + 2) (cgP (k + 2) + 1) (cgP (k + 2)) (by omega) (by omega)]

theorem cgU_strictMono_succ (n : Nat) : cgU n < cgU (n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [cgU_zero, cgU_one]; omega
    | succ m =>
      rw [cgU_rec_step (m + 2) (by omega)]
      have e : m + 2 - 1 = m + 1 := by omega
      rw [e]
      have hle : cgP (m + 2) ≤ m := by
        have hr : 2 ≤ cgR (m + 2) := cgR_ge_two (by omega)
        simp only [cgP]
        omega
      have hmono : ∀ a b, a ≤ b → b ≤ m + 1 → cgU a ≤ cgU b := by
        intro a b hab hb
        induction hab with
        | refl => exact Nat.le_refl _
        | @step c h iha =>
          exact Nat.le_trans (iha (by omega)) (Nat.le_of_lt (ih c (by omega)))
      have hlt2 : cgU (cgP (m + 2)) < cgU (m + 1) :=
        Nat.lt_of_le_of_lt (hmono _ _ hle (by omega)) (ih m (by omega))
      omega

theorem cgU_mono {a b : Nat} (h : a ≤ b) : cgU a ≤ cgU b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih => exact Nat.le_trans ih (Nat.le_of_lt (cgU_strictMono_succ m))

theorem cgU_strictMono {a b : Nat} (h : a < b) : cgU a < cgU b :=
  Nat.lt_of_lt_of_le (cgU_strictMono_succ a) (cgU_mono h)

theorem cgU_rec_add {n : Nat} (hn : 2 ≤ n) :
    cgU n + cgU (cgP n) = 2 * cgU (n - 1) := by
  rw [cgU_rec_step n hn]
  have hle : cgP n ≤ n - 1 := by
    have := cgR_ge_two hn
    simp only [cgP]
    omega
  have : cgU (cgP n) ≤ cgU (n - 1) := cgU_mono hle
  omega

/-! ## Part 3: Signed Subset Sums with Balance and Exact Inductive Interval Coverage -/

/-- `Reachable N k z` means `z = ∑_{j < N} ε_j u_j` with `ε_j ∈ {-1, 0, 1}` and `∑ ε_j = k`. -/
inductive Reachable : Nat → Int → Int → Prop
  | zero : Reachable 0 0 0
  | keep {N k z} : Reachable N k z → Reachable (N + 1) k z
  | add  {N k z} : Reachable N k z → Reachable (N + 1) (k + 1) (z + (cgU N : Int))
  | sub  {N k z} : Reachable N k z → Reachable (N + 1) (k - 1) (z - (cgU N : Int))

theorem Reachable.neg {N k z} (h : Reachable N k z) : Reachable N (-k) (-z) := by
  induction h with
  | zero => exact .zero
  | keep _ ih => exact ih.keep
  | @add M k z _ ih =>
    have h1 := ih.sub
    have hk : -k - 1 = -(k + 1) := by omega
    have hz : -z - (cgU M : Int) = -(z + (cgU M : Int)) := by omega
    rw [hk, hz] at h1
    exact h1
  | @sub M k z _ ih =>
    have h1 := ih.add
    have hk : -k + 1 = -(k - 1) := by omega
    have hz : -z + (cgU M : Int) = -(z - (cgU M : Int)) := by omega
    rw [hk, hz] at h1
    exact h1

theorem Reachable.zero_at (N : Nat) : Reachable N 0 0 := by
  induction N with
  | zero => exact .zero
  | succ N ih => exact ih.keep

/-- Partial sum `sumU a len = ∑_{j = 0}^{len - 1} cgU (a + j)`. -/
def sumU (a : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => sumU a len + cgU (a + len)

/-- Partial sum `sumP a len = ∑_{j = 0}^{len - 1} cgU (cgP (a + j))`. -/
def sumP (a : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => sumP a len + cgU (cgP (a + len))

theorem sumU_succ_left (a len : Nat) :
    sumU a (len + 1) = cgU a + sumU (a + 1) len := by
  induction len with
  | zero => simp [sumU]
  | succ l ih =>
    change sumU a (l + 1) + cgU (a + (l + 1)) = cgU a + (sumU (a + 1) l + cgU (a + 1 + l))
    rw [ih]
    have e : a + (l + 1) = a + 1 + l := by omega
    rw [e]
    omega

theorem sumP_succ_left (a len : Nat) :
    sumP a (len + 1) = cgU (cgP a) + sumP (a + 1) len := by
  induction len with
  | zero => simp [sumP]
  | succ l ih =>
    change sumP a (l + 1) + cgU (cgP (a + (l + 1))) =
      cgU (cgP a) + (sumP (a + 1) l + cgU (cgP (a + 1 + l)))
    rw [ih]
    have e : a + (l + 1) = a + 1 + l := by omega
    rw [e]
    omega

/-- Left endpoint `L(m, k) = 1 + ∑_{j=1}^{k+1} u_{m+j} - u_{m+k+2}`. -/
def L (m k : Nat) : Int :=
  1 + (sumU (m + 1) (k + 1) : Int) - (cgU (m + k + 2) : Int)

/-- Right endpoint `R(m, k)`. -/
def R (m : Nat) : Nat → Int
  | 0 => (cgU (m + 2) : Int) - (cgU (m + 1) : Int) - 1
  | k + 1 => (sumU (m + 1 - k) k : Int) + (cgU (m + 1 - k) : Int) - 1

theorem L_zero_eq_neg_R_zero (m : Nat) : L m 0 = -R m 0 := by
  simp only [L, R, sumU, Nat.zero_add, Nat.add_zero]
  omega

theorem R_one_eq (m : Nat) : R m 1 = (cgU (m + 1) : Int) - 1 := by
  simp [R, sumU]

theorem L_sub_step (m k : Nat) : L (m + 1) k = -(cgU (m + 1) : Int) + L m (k + 1) := by
  simp only [L]
  rw [sumU_succ_left (m + 1) (k + 1)]
  have hidx : m + 1 + k + 2 = m + (k + 1) + 2 := by omega
  rw [hidx]
  omega

theorem R_add_step (m k : Nat) (hk : k ≤ m + 1) :
    R (m + 1) (k + 1) = (cgU (m + 1) : Int) + R m k := by
  cases k with
  | zero =>
    simp only [R, Nat.sub_zero, sumU, Nat.zero_add]
    have e : m + 1 + 1 = m + 2 := rfl
    rw [e]
    omega
  | succ j =>
    simp only [R]
    have h1 : m + 1 + 1 - (j + 1) = m + 1 - j := by omega
    rw [h1]
    simp only [sumU]
    have h2 : m + 1 - j + j = m + 1 := by omega
    rw [h2]
    omega

/-- Identity A: `L(m, k) - L(m + 1, k) = u_{m+1} - u_{p(m + k + 3)}`. -/
theorem L_diff_keep (m k : Nat) :
    L m k - L (m + 1) k = (cgU (m + 1) : Int) - (cgU (cgP (m + k + 3)) : Int) := by
  simp only [L]
  have hs1 : sumU (m + 1) (k + 2) = sumU (m + 1) (k + 1) + cgU (m + 1 + (k + 1)) := rfl
  have hs2 : sumU (m + 1) (k + 2) = cgU (m + 1) + sumU (m + 2) (k + 1) :=
    sumU_succ_left (m + 1) (k + 1)
  have hrec := cgU_rec_add (n := m + k + 3) (by omega)
  have heq : m + 1 + (k + 1) = m + k + 2 := by omega
  have heq2 : m + 1 + k + 2 = m + k + 3 := by omega
  have heq3 : m + 1 + 1 = m + 2 := rfl
  rw [heq] at hs1
  rw [heq2, heq3]
  have hsub : (m + k + 3) - 1 = m + k + 2 := by omega
  rw [hsub] at hrec
  omega

/-- Identity B: `(u_{m+1} + L(m, k)) - L(m, k + 1) = u_{m+1} - u_{p(m + k + 3)}`. -/
theorem L_diff_add (m k : Nat) :
    ((cgU (m + 1) : Int) + L m k) - L m (k + 1) =
    (cgU (m + 1) : Int) - (cgU (cgP (m + k + 3)) : Int) := by
  have hsub := L_sub_step m k
  have hkeep := L_diff_keep m k
  omega

/-- Telescoping form: `u_{m+1} + L(m, k) = 1 + ∑_{j=0}^{k} u_{p(m + 2 + j)}`. -/
theorem u_add_L_eq_sumP (m k : Nat) :
    (cgU (m + 1) : Int) + L m k = 1 + (sumP (m + 2) (k + 1) : Int) := by
  induction k with
  | zero =>
    simp only [L, sumU, sumP, Nat.zero_add, Nat.add_zero]
    have hrec := cgU_rec_add (n := m + 2) (by omega)
    have hsub : (m + 2) - 1 = m + 1 := by omega
    rw [hsub] at hrec
    omega
  | succ k ih =>
    have hstep := L_diff_add m k
    change (cgU (m + 1) : Int) + L m (k + 1) =
      1 + ((sumP (m + 2) (k + 1) + cgU (cgP (m + 2 + (k + 1))) : Nat) : Int)
    have hidx : m + 2 + (k + 1) = m + k + 3 := by omega
    rw [hidx]
    omega

/-- Termwise comparison: if `cgP (m + 1 + k + 1) < m + 1`, then `I_0` meets `I_pos`. -/
theorem overlap_bound {m k : Nat} (hk : 1 ≤ k) (hp : cgP (m + 1 + k + 1) < m + 1) :
    (cgU (m + 1) : Int) + L m (k - 1) ≤ R m k + 1 := by
  have hle : k ≤ m + 1 := cgP_lt_imp_k_le hk hp
  rw [u_add_L_eq_sumP]
  have hsub1 : (k - 1) + 1 = k := by omega
  rw [hsub1]
  cases k with
  | zero => omega
  | succ j =>
    simp only [R]
    suffices hnat : 1 + sumP (m + 2) (j + 1) ≤ sumU (m + 1 - j) j + cgU (m + 1 - j) by omega
    rw [sumP_succ_left]
    have h0 : cgP (m + 2) ≤ m - j := by
      have := cgP_shift_bound (m := m + 1) (k := j + 1) (by omega) hp 0
      simpa using this
    have h0_lt : cgP (m + 2) < m + 1 - j := by omega
    have hu0 : 1 + cgU (cgP (m + 2)) ≤ cgU (m + 1 - j) := by
      have := cgU_strictMono h0_lt
      omega
    have htail : ∀ t, t ≤ j → sumP (m + 3) t ≤ sumU (m + 1 - j) t := by
      intro t ht
      induction t with
      | zero => simp [sumP, sumU]
      | succ t iht =>
        simp only [sumP, sumU]
        have hstep : cgP (m + 3 + t) ≤ m + 1 - j + t := by
          have := cgP_shift_bound (m := m + 1) (k := j + 1) (by omega) hp (t + 1)
          have ha : m + 1 + 1 + (t + 1) = m + 3 + t := by omega
          have hb : m + 1 - (j + 1) + (t + 1) = m + 1 - j + t := by omega
          rw [ha, hb] at this
          exact this
        have hut : cgU (cgP (m + 3 + t)) ≤ cgU (m + 1 - j + t) := cgU_mono hstep
        have := iht (by omega)
        omega
    have e3 : m + 2 + 1 = m + 3 := rfl
    rw [e3]
    have := htail j (Nat.le_refl j)
    omega

/-- Main inductive coverage theorem: for all `m ≥ 0` and `0 ≤ k ≤ m + 1`, every integer in
`[L m k, R m k]` is a bias-`k` signed subset sum of `{u_0, ..., u_m}`. -/
theorem cg_coverage (m : Nat) :
    ∀ k ≤ m + 1, ∀ z : Int, L m k ≤ z → z ≤ R m k → Reachable (m + 1) k z := by
  induction m with
  | zero =>
    intro k hk z hL hR
    cases k with
    | zero =>
      have hL0 : L 0 0 = 0 := by decide
      have hR0 : R 0 0 = 0 := by decide
      have hz : z = 0 := by omega
      subst hz
      exact Reachable.zero_at 1
    | succ k' =>
      have hk0 : k' = 0 := by omega
      subst hk0
      change L 0 1 ≤ z at hL
      change z ≤ R 0 1 at hR
      have hL1 : L 0 1 = 0 := by decide
      have hR1 : R 0 1 = 0 := by decide
      have hz : z = 0 := by omega
      subst hz
      have hadd := Reachable.add (N := 0) (k := 0) (z := 0) .zero
      have hu0 : cgU 0 = 0 := rfl
      simpa [hu0] using hadd
  | succ m ih =>
    intro k hk z hL hR
    cases k with
    | zero =>
      -- Exact partition: [L(m+1, 0), -1] ∪ {0} ∪ [1, R(m+1, 0)]
      by_cases hz0 : z = 0
      · subst hz0; exact Reachable.zero_at (m + 2)
      · by_cases hneg : z < 0
        · have hsub : L (m + 1) 0 = -(cgU (m + 1) : Int) + L m 1 := L_sub_step m 0
          have hR1 := R_one_eq m
          have hr : Reachable (m + 1) 1 (z + (cgU (m + 1) : Int)) :=
            ih 1 (by omega) (z + (cgU (m + 1) : Int)) (by omega) (by omega)
          have hstep := hr.sub
          have hk0 : (1 : Int) - 1 = 0 := by omega
          have hz' : z + (cgU (m + 1) : Int) - (cgU (m + 1) : Int) = z := by omega
          rw [hk0, hz'] at hstep
          exact hstep
        · have hL0 : L (m + 1) 0 = -R (m + 1) 0 := L_zero_eq_neg_R_zero (m + 1)
          have hsub : L (m + 1) 0 = -(cgU (m + 1) : Int) + L m 1 := L_sub_step m 0
          have hR1 := R_one_eq m
          have hr : Reachable (m + 1) 1 ((cgU (m + 1) : Int) - z) :=
            ih 1 (by omega) ((cgU (m + 1) : Int) - z) (by omega) (by omega)
          have hadd := hr.neg.add
          have hk0 : (-1 : Int) + 1 = 0 := by omega
          have hz' : -((cgU (m + 1) : Int) - z) + (cgU (m + 1) : Int) = z := by omega
          rw [hk0, hz'] at hadd
          exact hadd
    | succ j =>
      -- k = j + 1 ≥ 1
      have hRadd : R (m + 1) (j + 1) = (cgU (m + 1) : Int) + R m j := R_add_step m j (by omega)
      by_cases hpos : (cgU (m + 1) : Int) + L m j ≤ z
      · -- Covered by I_pos = u_{m+1} + S_j(m)
        have hr : Reachable (m + 1) (j : Int) (z - (cgU (m + 1) : Int)) :=
          ih j (by omega) (z - (cgU (m + 1) : Int)) (by omega) (by omega)
        have hadd := hr.add
        have hk' : (j : Int) + 1 = ((j + 1 : Nat) : Int) := by omega
        have hz' : z - (cgU (m + 1) : Int) + (cgU (m + 1) : Int) = z := by omega
        rw [hk', hz'] at hadd
        exact hadd
      · -- z < u_{m+1} + L m j; hence L(m+1, j+1) < u_{m+1} + L m j, forcing cgP (m + j + 3) < m + 1
        have hp1 : cgP (m + 1 + (j + 1) + 1) < m + 1 := Decidable.byContradiction fun hge => by
          have hge' : m + 1 ≤ cgP (m + j + 3) := by
            have e : m + 1 + (j + 1) + 1 = m + j + 3 := by omega
            rw [e] at hge
            omega
          have hu1 : cgU (m + 1) ≤ cgU (cgP (m + j + 3)) := cgU_mono hge'
          have hB := L_diff_add m j
          have hp2 : cgP (m + j + 3) ≤ cgP (m + j + 4) := cgP_mono_succ (by omega)
          have hu2 : cgU (m + 1) ≤ cgU (cgP (m + j + 4)) := cgU_mono (Nat.le_trans hge' hp2)
          have hA := L_diff_keep m (j + 1)
          have heq1 : m + (j + 1) + 3 = m + j + 4 := by omega
          rw [heq1] at hA
          omega
        have hj1_le : j + 1 ≤ m + 1 := cgP_lt_imp_k_le (m := m + 1) (k := j + 1) (by omega) hp1
        have hov1 : (cgU (m + 1) : Int) + L m j ≤ R m (j + 1) + 1 := by
          have := overlap_bound (m := m) (k := j + 1) (by omega) hp1
          simpa using this
        by_cases hmid : L m (j + 1) ≤ z
        · -- Covered by I_0 = S_{j+1}(m)
          exact (ih (j + 1) hj1_le z hmid (by omega)).keep
        · -- z < L m (j + 1), so L(m+1, j+1) < L m (j+1), forcing cgP (m + j + 4) < m + 1
          have hp2 : cgP (m + 1 + (j + 2) + 1) < m + 1 := Decidable.byContradiction fun hge => by
            have hge' : m + 1 ≤ cgP (m + (j + 1) + 3) := by
              have e : m + 1 + (j + 2) + 1 = m + (j + 1) + 3 := by omega
              rw [e] at hge
              omega
            have hu : cgU (m + 1) ≤ cgU (cgP (m + (j + 1) + 3)) := cgU_mono hge'
            have hA := L_diff_keep m (j + 1)
            omega
          have hj2_le : j + 2 ≤ m + 1 := cgP_lt_imp_k_le (m := m + 1) (k := j + 2) (by omega) hp2
          have hov2 : (cgU (m + 1) : Int) + L m (j + 1) ≤ R m (j + 2) + 1 := by
            have := overlap_bound (m := m) (k := j + 2) (by omega) hp2
            simpa using this
          have hLsub : L (m + 1) (j + 1) = -(cgU (m + 1) : Int) + L m (j + 2) := L_sub_step m (j + 1)
          have hr : Reachable (m + 1) ((j + 2 : Nat) : Int) (z + (cgU (m + 1) : Int)) :=
            ih (j + 2) hj2_le (z + (cgU (m + 1) : Int)) (by omega) (by omega)
          have hsub := hr.sub
          have hk' : ((j + 2 : Nat) : Int) - 1 = ((j + 1 : Nat) : Int) := by omega
          have hz' : z + (cgU (m + 1) : Int) - (cgU (m + 1) : Int) = z := by omega
          rw [hk', hz'] at hsub
          exact hsub

/-! ## Part 4: Conway–Guy Tail, Double Forbidden Bands, and Sharp Dichotomy -/

/-- The smallest Conway–Guy element `a_0(n) = u_n - u_{n-1}`. -/
def cgA0 (n : Nat) : Nat := cgU n - cgU (n - 1)

/-- The second smallest Conway–Guy element `a_1(n) = u_n - u_{n-2}`. -/
def cgA1 (n : Nat) : Nat := cgU n - cgU (n - 2)

/-- Top `N` elements `[u_n - u_{N-1}, ..., u_n - u_0]` of the `n`-element Conway–Guy set. -/
def cgTailAux (n : Nat) : Nat → List Nat
  | 0 => []
  | N + 1 => (cgU n - cgU N) :: cgTailAux n N

/-- The top `(n - 2)` core `C_{n-2} = S_n \ {a_0(n), a_1(n)}`. -/
def cgTail (n : Nat) : List Nat := cgTailAux n (n - 2)

theorem reachable_to_sum_diff {n N : Nat} {k z : Int} (hN : N ≤ n)
    (hr : Reachable N k z) :
    ∃ u ∈ sums (cgTailAux n N), ∃ v ∈ sums (cgTailAux n N),
      (u : Int) - (v : Int) = k * (cgU n : Int) - z := by
  induction hr with
  | zero =>
    exact ⟨0, by simp [cgTailAux, sums], 0, by simp [cgTailAux, sums], by omega⟩
  | @keep M k z _ ih =>
    obtain ⟨u, hu, v, hv, heq⟩ := ih (by omega)
    exact ⟨u, mem_sums_keep hu, v, mem_sums_keep hv, heq⟩
  | @add M k z _ ih =>
    obtain ⟨u, hu, v, hv, heq⟩ := ih (by omega)
    have hle : cgU M ≤ cgU n := cgU_mono (by omega)
    refine ⟨u + (cgU n - cgU M), mem_sums_take hu, v, mem_sums_keep hv, ?_⟩
    have hcast : ((cgU n - cgU M : Nat) : Int) = (cgU n : Int) - (cgU M : Int) := by omega
    have hmul : (k + 1) * (cgU n : Int) = k * (cgU n : Int) + (cgU n : Int) := by
      rw [Int.add_mul, Int.one_mul]
    omega
  | @sub M k z _ ih =>
    obtain ⟨u, hu, v, hv, heq⟩ := ih (by omega)
    have hle : cgU M ≤ cgU n := cgU_mono (by omega)
    refine ⟨u, mem_sums_keep hu, v + (cgU n - cgU M), mem_sums_take hv, ?_⟩
    have hcast : ((cgU n - cgU M : Nat) : Int) = (cgU n : Int) - (cgU M : Int) := by omega
    have hmul : (k - 1) * (cgU n : Int) = k * (cgU n : Int) - (cgU n : Int) := by
      rw [Int.sub_mul, Int.one_mul]
    omega

/-- Double Forbidden-Band Theorem (Band 1): every `d ∈ [1, a_1 - a_0 - 1]` is a subset-sum
difference of `cgTail n`, for all `n ≥ 5`. -/
theorem band1_forbidden {n d : Nat} (hn : 5 ≤ n) (hd1 : 1 ≤ d) (hd2 : d < cgA1 n - cgA0 n) :
    ∃ u ∈ sums (cgTail n), ∃ v ∈ sums (cgTail n), u = v + d := by
  have hm : n - 2 = (n - 3) + 1 := by omega
  have h1 : cgU (n - 2) < cgU (n - 1) := cgU_strictMono (by omega)
  have h2 : cgU (n - 1) < cgU n := cgU_strictMono (by omega)
  have hL : L (n - 3) 0 ≤ -(d : Int) := by
    simp only [L, sumU, Nat.zero_add, Nat.add_zero, cgA0, cgA1] at *
    have e1 : n - 3 + 1 = n - 2 := by omega
    have e2 : n - 3 + 2 = n - 1 := by omega
    rw [e1, e2]
    omega
  have hR : -(d : Int) ≤ R (n - 3) 0 := by
    simp only [R, cgA0, cgA1] at *
    have e1 : n - 3 + 1 = n - 2 := by omega
    have e2 : n - 3 + 2 = n - 1 := by omega
    rw [e1, e2]
    omega
  have hr : Reachable (n - 2) 0 (-(d : Int)) := by
    rw [hm]
    exact cg_coverage (n - 3) 0 (by omega) (-(d : Int)) hL hR
  obtain ⟨u, hu, v, hv, heq⟩ := reachable_to_sum_diff (n := n) (N := n - 2) (by omega) hr
  exact ⟨u, hu, v, hv, by omega⟩

/-- Double Forbidden-Band Theorem (Band 2): every `d ∈ [a_1 + 1, a_0 + a_1 - 1]` is a subset-sum
difference of `cgTail n`, for all `n ≥ 5`. -/
theorem band2_forbidden {n d : Nat} (hn : 5 ≤ n) (hd1 : cgA1 n < d) (hd2 : d < cgA0 n + cgA1 n) :
    ∃ u ∈ sums (cgTail n), ∃ v ∈ sums (cgTail n), u = v + d := by
  have hm : n - 2 = (n - 3) + 1 := by omega
  have h1 : cgU (n - 2) < cgU (n - 1) := cgU_strictMono (by omega)
  have h2 : cgU (n - 1) < cgU n := cgU_strictMono (by omega)
  let z : Int := (cgU n : Int) - (d : Int)
  have hL : L (n - 3) 1 ≤ z := by
    simp only [L, sumU, Nat.zero_add, Nat.add_zero, z, cgA0, cgA1] at *
    have e1 : n - 3 + 1 = n - 2 := by omega
    rw [e1]
    have e2 : n - 2 + 1 = n - 1 := by omega
    have e3 : n - 2 + 2 = n := by omega
    rw [e2, e3]
    omega
  have hR : z ≤ R (n - 3) 1 := by
    rw [R_one_eq]
    simp only [z, cgA1] at *
    have e1 : n - 3 + 1 = n - 2 := by omega
    rw [e1]
    omega
  have hr : Reachable (n - 2) 1 z := by
    rw [hm]
    exact cg_coverage (n - 3) 1 (by omega) z hL hR
  obtain ⟨u, hu, v, hv, heq⟩ := reachable_to_sum_diff (n := n) (N := n - 2) (by omega) hr
  simp only [Int.one_mul, z] at heq
  exact ⟨u, hu, v, hv, by omega⟩

/-- Exact recurrence identity: `3(a_1(n) - a_0(n)) - a_1(n) = u_{p(n)} - u_{p(n - 1)}`. -/
theorem step_identity {n : Nat} (hn : 3 ≤ n) :
    (3 * (cgA1 n - cgA0 n) : Int) - (cgA1 n : Int) =
    (cgU (cgP n) : Int) - (cgU (cgP (n - 1)) : Int) := by
  have h1 : cgU (n - 2) < cgU (n - 1) := cgU_strictMono (by omega)
  have h2 : cgU (n - 1) < cgU n := cgU_strictMono (by omega)
  have r1 := cgU_rec_add (n := n) (by omega)
  have r2 := cgU_rec_add (n := n - 1) (by omega)
  have e : n - 1 - 1 = n - 2 := by omega
  rw [e] at r2
  simp only [cgA0, cgA1]
  omega

/-- No element in `{x, y, y - x, x + y}` may be a subset-sum difference of `t` when
`y :: x :: t` has distinct subset sums. -/
private theorem no_four_diffs {t : List Nat} {x y : Nat} (hxy : x < y)
    (h : (sums (y :: x :: t)).Nodup) :
    (∀ u ∈ sums t, ∀ v ∈ sums t, u ≠ v + x) ∧
    (∀ u ∈ sums t, ∀ v ∈ sums t, u ≠ v + y) ∧
    (∀ u ∈ sums t, ∀ v ∈ sums t, u ≠ v + (y - x)) ∧
    (∀ u ∈ sums t, ∀ v ∈ sums t, u ≠ v + (x + y)) := by
  have hx : (sums (x :: t)).Nodup := (List.pairwise_append.mp h).1
  refine ⟨fun u hu v hv => nodup_cons_no_diff hx hu hv,
    fun u hu v hv => nodup_cons_no_diff h (mem_sums_keep hu) (mem_sums_keep hv),
    fun u hu v hv eq => nodup_cons_no_diff h (mem_sums_take hu) (mem_sums_keep hv) (by omega),
    fun u hu v hv eq => nodup_cons_no_diff h (mem_sums_keep hu) (mem_sums_take hv) (by omega)⟩

/-- All-`n` Sharp Dichotomy Theorem for Conway–Guy Tails (`n ≥ 5`):
Any distinct-subset-sum extension `0 < x < y < a_0(n) + a_1(n)` of `cgTail n` is either
1. the Conway–Guy pair `(a_0(n), a_1(n))`, or
2. the twin `(a_1(n) - a_0(n), a_0(n))`, which can occur only at triangular transitions
   `cgP n = cgP (n - 1)` (`n ∈ {5, 8, 12, 17, 23, ...}`). -/
theorem tail_rigidity_dichotomy {n x y : Nat} (hn : 5 ≤ n)
    (hx : 0 < x) (hxy : x < y) (hy : y < cgA0 n + cgA1 n)
    (hnd : (sums (y :: x :: cgTail n)).Nodup) :
    (x = cgA0 n ∧ y = cgA1 n) ∨
    (cgP n = cgP (n - 1) ∧ x = cgA1 n - cgA0 n ∧ y = cgA0 n) := by
  obtain ⟨nx, ny, ndiff, nsum⟩ := no_four_diffs hxy hnd
  have hx_ge : cgA1 n - cgA0 n ≤ x := Decidable.byContradiction fun hlt => by
    obtain ⟨u, hu, v, hv, eq⟩ := band1_forbidden hn hx (by omega)
    exact nx u hu v hv eq
  have hdiff_ge : cgA1 n - cgA0 n ≤ y - x := Decidable.byContradiction fun hlt => by
    obtain ⟨u, hu, v, hv, eq⟩ := band1_forbidden (d := y - x) hn (by omega) (by omega)
    exact ndiff u hu v hv eq
  have hy_le : y ≤ cgA1 n := Decidable.byContradiction fun hgt => by
    obtain ⟨u, hu, v, hv, eq⟩ := band2_forbidden hn (by omega) hy
    exact ny u hu v hv eq
  have hsum_not_band2 : ¬ (cgA1 n < x + y ∧ x + y < cgA0 n + cgA1 n) := by
    rintro ⟨h1, h2⟩
    obtain ⟨u, hu, v, hv, eq⟩ := band2_forbidden hn h1 h2
    exact nsum u hu v hv eq
  have h1 : cgU (n - 2) < cgU (n - 1) := cgU_strictMono (by omega)
  have h2 : cgU (n - 1) < cgU n := cgU_strictMono (by omega)
  have ha0_lt_a1 : cgA0 n < cgA1 n := by simp only [cgA0, cgA1]; omega
  have hsum_le : x + y ≤ cgA0 n + cgA1 n := by omega
  by_cases htop : x + y = cgA0 n + cgA1 n
  · exact Or.inl ⟨by omega, by omega⟩
  · have hsum_le_a1 : x + y ≤ cgA1 n := by omega
    have hstep := step_identity (n := n) (by omega)
    have hpmono : cgP (n - 1) ≤ cgP n := cgP_mono (by omega) (by omega)
    have hpeq : cgP n = cgP (n - 1) := Decidable.byContradiction fun hne => by
      have hlt : cgP (n - 1) < cgP n := by omega
      have hult : cgU (cgP (n - 1)) < cgU (cgP n) := cgU_strictMono hlt
      omega
    rw [hpeq] at hstep
    exact Or.inr ⟨hpeq, by omega, by omega⟩

/-- Corollary 1: Away from triangular transitions (`cgP n ≠ cgP (n - 1)`), `(a_0(n), a_1(n))`
is the unique distinct-subset-sum extension of `cgTail n` strictly below `a_0(n) + a_1(n)`. -/
theorem tail_unique_non_step {n x y : Nat} (hn : 5 ≤ n) (hns : cgP n ≠ cgP (n - 1))
    (hx : 0 < x) (hxy : x < y) (hy : y < cgA0 n + cgA1 n)
    (hnd : (sums (y :: x :: cgTail n)).Nodup) :
    x = cgA0 n ∧ y = cgA1 n := by
  rcases tail_rigidity_dichotomy hn hx hxy hy hnd with h | ⟨heq, _⟩
  · exact h
  · exact False.elim (hns heq)

/-- Corollary 2: At every triangular transition (`cgP n = cgP (n - 1)`), if the Conway–Guy set
has distinct subset sums, then replacing `a_1(n)` by `a_1(n) - a_0(n)` yields a same-height twin
with distinct subset sums. -/
theorem tail_twin_exists {n : Nat} (hn : 5 ≤ n) (hstep : cgP n = cgP (n - 1))
    (hcg : (sums (cgA1 n :: cgA0 n :: cgTail n)).Nodup) :
    (sums (cgA0 n :: (cgA1 n - cgA0 n) :: cgTail n)).Nodup := by
  have hid := step_identity (n := n) (by omega)
  rw [hstep] at hid
  have h1 : cgU (n - 2) < cgU (n - 1) := cgU_strictMono (by omega)
  have h2 : cgU (n - 1) < cgU n := cgU_strictMono (by omega)
  have ha0_lt_a1 : cgA0 n < cgA1 n := by simp only [cgA0, cgA1]; omega
  let d := cgA1 n - cgA0 n
  have ha0 : cgA0 n = 2 * d := by omega
  have ha1 : cgA1 n = 3 * d := by omega
  have hsub : 3 * d - 2 * d = d := by omega
  rw [ha0, ha1] at hcg ⊢
  rw [hsub]
  exact swap_3d_to_d hcg

/-! ## Concrete sanity checks linking the all-`n` theory to `n = 11` and `n = 12` -/

private theorem cgU_val_2 : cgU 2 = 2 := by rw [cgU_rec_step 2 (by decide)]; rfl
private theorem cgU_val_3 : cgU 3 = 4 := by
  rw [cgU_rec_step 3 (by decide)]; change 2 * cgU 2 - cgU 0 = 4; rw [cgU_val_2, cgU_zero]
private theorem cgU_val_4 : cgU 4 = 7 := by
  rw [cgU_rec_step 4 (by decide)]; change 2 * cgU 3 - cgU 1 = 7; rw [cgU_val_3, cgU_one]
private theorem cgU_val_5 : cgU 5 = 13 := by
  rw [cgU_rec_step 5 (by decide)]; change 2 * cgU 4 - cgU 1 = 13; rw [cgU_val_4, cgU_one]
private theorem cgU_val_6 : cgU 6 = 24 := by
  rw [cgU_rec_step 6 (by decide)]; change 2 * cgU 5 - cgU 2 = 24; rw [cgU_val_5, cgU_val_2]
private theorem cgU_val_7 : cgU 7 = 44 := by
  rw [cgU_rec_step 7 (by decide)]; change 2 * cgU 6 - cgU 3 = 44; rw [cgU_val_6, cgU_val_3]
private theorem cgU_val_8 : cgU 8 = 84 := by
  rw [cgU_rec_step 8 (by decide)]; change 2 * cgU 7 - cgU 3 = 84; rw [cgU_val_7, cgU_val_3]
private theorem cgU_val_9 : cgU 9 = 161 := by
  rw [cgU_rec_step 9 (by decide)]; change 2 * cgU 8 - cgU 4 = 161; rw [cgU_val_8, cgU_val_4]
private theorem cgU_val_10 : cgU 10 = 309 := by
  rw [cgU_rec_step 10 (by decide)]; change 2 * cgU 9 - cgU 5 = 309; rw [cgU_val_9, cgU_val_5]
private theorem cgU_val_11 : cgU 11 = 594 := by
  rw [cgU_rec_step 11 (by decide)]; change 2 * cgU 10 - cgU 6 = 594; rw [cgU_val_10, cgU_val_6]
private theorem cgU_val_12 : cgU 12 = 1164 := by
  rw [cgU_rec_step 12 (by decide)]; change 2 * cgU 11 - cgU 6 = 1164; rw [cgU_val_11, cgU_val_6]

theorem cg_n11_params :
    cgU 11 = 594 ∧ cgA0 11 = 285 ∧ cgA1 11 = 433 ∧
    cgA0 11 + cgA1 11 = 718 ∧ cgP 11 ≠ cgP 10 ∧
    cgTail 11 = [510, 550, 570, 581, 587, 590, 592, 593, 594] := by
  simp only [cgA0, cgA1, cgTail, cgTailAux, cgU_val_11, cgU_val_10, cgU_val_9, cgU_val_8,
    cgU_val_7, cgU_val_6, cgU_val_5, cgU_val_4, cgU_val_3, cgU_val_2, cgU_one, cgU_zero]
  decide

theorem cg_n12_step :
    cgU 12 = 1164 ∧ cgA0 12 = 570 ∧ cgA1 12 = 855 ∧ cgP 12 = cgP 11 := by
  simp only [cgA0, cgA1, cgU_val_12, cgU_val_11, cgU_val_10]
  decide

#print axioms swap_3d_to_d
#print axioms cg_coverage
#print axioms band1_forbidden
#print axioms band2_forbidden
#print axioms tail_rigidity_dichotomy
#print axioms tail_unique_non_step
#print axioms tail_twin_exists
#print axioms cg_n11_params
#print axioms cg_n12_step
end ConwayGuy
