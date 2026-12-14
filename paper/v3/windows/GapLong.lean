import GapFirstFrame
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy JungPersistence

/-- The extra weight at the exceptional step can be charged to the last
available slot if the cut is strictly beyond that step. -/
theorem long_margin {a : Nat} (lo : 11≤a) :
    P a+cgU (a-1)+50<(cgU (a+1):Int) := by
  induction lo with
  | refl => decide
  | @step a lo ih =>
    change 11≤a at lo
    have one := cgU_rec_add (by omega : 2≤a+1)
    have two := cgU_rec_add (by omega : 2≤a+2)
    rw [Nat.add_sub_cancel] at one
    rw [show a+2-1=a+1 by omega] at two
    have q : 5≤cgR (a+2) := (cgR_ge_iff (by omega) (by decide)).mpr
      (by change 8≤a+2; omega)
    have x := cgU_mono (by unfold cgP; omega : cgP (a+2)≤a-3)
    have y := cgU_mono (cgP_mono_succ (by omega : 2≤a+1))
    change cgU (cgP (a+1))≤cgU (cgP (a+2)) at y
    have s := JungEntry.growth (a-3)
    have b := JungEntry.growth (a-2)
    rw [show a-3+1=a-2 by omega] at s
    rw [show a-2+1=a-1 by omega] at b
    change P (a+1)+cgU (a+1-1)+50<(cgU (a+2):Int)
    rw [P,Nat.add_sub_cancel]; omega

theorem extra_bound {h n : Nat} {v : Vec} (up : ∀ i, 1≤i → i<n →
    v i-v (i+1)≤(if i=h then 2 else 1)) :
    dot n v-v n*(cgU n:Int)≤P n+(if h<n then (cgU h:Int) else 0) := by
  induction n with
  | zero => simp [dot,total,cgU_zero,P]
  | succ n ih =>
    have small := ih (fun i l u => up i l (by omega))
    have bound : (v n-v (n+1))*(cgU n:Int)≤cgU n+(if n=h then (cgU h:Int) else 0) := by
      by_cases z : n=0
      · subst n; simp [cgU_zero]; split <;> omega
      have a := Int.mul_le_mul_of_nonneg_right (up n (by omega) (by omega))
        (Int.ofNat_nonneg (cgU n))
      by_cases e : n=h
      · subst n; rw [if_pos rfl] at a ⊢; omega
      rw [if_neg e,Int.one_mul] at a
      rw [if_neg e]; omega
    rw [dot_step,P,d,Nat.add_sub_cancel,Int.mul_sub]
    rw [Int.sub_mul] at bound
    split at small <;> split at bound <;> split <;> omega

theorem extra_cost {h a : Nat} {v : Vec} (lo : 10≤h) (ha : 8≤a)
    (up : ∀ i, 1≤i → i<a → v i-v (i+1)≤(if i=h then 2 else 1))
    (neg : v a<0) : dot a v-d (a+1)< -50 := by
  have lim := extra_bound up
  have val := Int.mul_le_mul_of_nonneg_right (show v a≤ -1 by omega) (Int.ofNat_nonneg (cgU a))
  rw [Int.neg_one_mul] at val
  rw [d,Nat.add_sub_cancel]
  split at lim
  · next live =>
      have := long_margin (show 11≤a by omega)
      have := cgU_mono (show h≤a-1 by omega)
      omega
  · have := margin ha; omega

/-- Once the residual is nonpositive and nondecreasing on the active front,
the full target survives on the prefix. The first step of the front may be flat. -/
theorem exact_front {a m t : Nat} {z : Vec} (atm : a<t) (tm : t≤m)
    (inc : ∀ i, a≤i → i<t-1 → z i≤z (i+1)) (edge : z (t-1)≤0)
    (finish : ∀ i, t≤i → i≤m → z i=0) (lim : -50≤dot m z)
    (cost : z a<0 → dot a z-d (a+1)< -50) : dot a z=dot m z := by
  have nonpos (i : Nat) (lo : a≤i) (hi : i≤m) : z i≤0 := by
    by_cases e : t≤i
    · rw [finish _ e hi]; omega
    exact Int.le_trans (chain (by omega : i≤t-1) (fun j l r => inc j (by omega) r)) edge
  by_cases neg : z a<0
  · rcases tail_cost z (by omega : a≤m) (fun i l u => nonpos i (by omega) u) with e|c
    · exact e.symm
    · have := cost neg; omega
  have flat (i : Nat) (l : a<i) (u : i≤m) : z i=0 := by
    by_cases right : t≤i
    · exact finish i right u
    have left := chain (z:=z) (by omega : a≤i) (fun j lo hi => inc j lo (by omega))
    have := nonpos i (by omega) u
    omega
  unfold dot
  have te : total (fun j => z j*d j) m =
      total (fun j => if j≤a then z j*d j else 0) m := by
    apply total_congr
    intro j _ u
    by_cases early : j≤a
    · simp [early]
    simp [early,flat _ (by omega) u]
  rw [te,cut,Nat.min_eq_right (by omega : a≤m)]

#print axioms long_margin
#print axioms extra_bound
#print axioms extra_cost
#print axioms exact_front
end CGGap
