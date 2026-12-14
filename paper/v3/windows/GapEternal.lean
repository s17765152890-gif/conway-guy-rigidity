import GapLongCut
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy JungPersistence

theorem late_indices {m n : Nat} (hm : 1≤m) (late : N m≤n) :
    19≤n ∧ JungEntry.K m<n ∧ JungEntry.K m<g n ∧ JungEntry.K (m+1)+2≤n ∧
      (JungEntry.K m=10 ∨ 15≤JungEntry.K m) := by
  have t := JungEntry.next m
  have long : JungEntry.K (m+1)+2≤n := by
    unfold N at late
    split at late
    · next h =>
        subst m
        have a : JungEntry.K (1+1)=15 := by decide
        omega
    · omega
  have g0 : g (JungEntry.K (m+1)+2)=JungEntry.K m+1 := by
    rw [index_l,index_k]
    exact g_block (m+3) 0 (by omega)
  have s := mono long
  by_cases eq : m=1
  · subst m
    have k : JungEntry.K 1=10 := by decide
    have e : N 1=20 := by decide
    omega
  have k : 15≤JungEntry.K m := by
    by_cases b : m=2
    · subst m; decide
    have x := index_strict (show 2<m by omega)
    have a : JungEntry.K 2=15 := by decide
    omega
  omega

theorem tail_cut {m n : Nat} {v : Vec} (hm : 1≤m) (late : N m≤n)
    (init : Path (JungEntry.K m) v)
    (up : ∀ i, 1≤i → i<n → v i-v (i+1)≤(if i=JungEntry.K m then 2 else 1))
    (tail : ∀ i, JungEntry.K m<i → i<n → -1≤v i-v (i+1))
    (last : 0<v n)
    (choice : (Pair (dot n v) (v 1) ∧ v 10-v 11≤1) ∨ Pair (-(dot n v)) (-(v 1))) :
    ∃ a, 8≤a ∧ a<n ∧ dot a v=dot n v := by
  obtain ⟨big,kn,ng,reach,edge⟩ := late_indices hm late
  have anchor : Anchor (dot n v) (v 1) := by
    rcases choice with ⟨p,_⟩|p
    · exact p.root.up
    · exact Or.inr p.root
  by_cases bad : ∃ i, 14≤i ∧ i≤n ∧ rho v n i≤0
  · obtain ⟨i,lo,hi,neg⟩ := bad
    obtain ⟨b,lb,ub,bk,pos⟩ := last_bad (rho v n) hi neg
    have bg : b<g n := by
      by_cases e : g n≤b
      · have := tail_above last tail e (by omega) ub; omega
      omega
    have ce : c (JungEntry.K m)=JungEntry.K (m+1) := by
      rw [index_k,index_l]; exact c_tri (by omega)
    have ce' : c (JungEntry.K m+1)=JungEntry.K (m+1)+2 := by
      rw [index_k,index_l]; exact c_interior (m+3) 0 (by omega)
    exact long_cut (entry_floor hm) (by omega : 15≤b+1) bg ce ce' reach init up bk pos anchor
  · have s := init.restrict (entry_floor hm)
    have a := up 10 (by decide) (by omega)
    have b := up 11 (by decide) (by omega)
    have c := up 12 (by decide) (by omega)
    simp only [Nat.reduceAdd] at a b c
    rw [if_neg (by omega : 11≠JungEntry.K m)] at b
    rw [if_neg (by omega : 12≠JungEntry.K m)] at c
    exact False.elim (low_pair big (show Free 10 v from ⟨s.fixed,s.step⟩)
      (by split at a <;> omega) b c choice (by
        intro i lo hi
        apply Classical.byContradiction; intro z
        exact bad ⟨i,lo,hi,by omega⟩))

/-- A shifted single-entry path cannot occur in any dimension.
The descending parameter is the endpoint, with the triangle held fixed. -/
theorem side_impossible {m : Nat} (hm : 1≤m) (n : Nat) (v : Vec)
    (kn : JungEntry.K m≤n) (s : Side (JungEntry.K m) n v) : False := by
  have floor := entry_floor hm
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases eq : JungEntry.K m=n
    · subst n
      exact anchor_path _ _ (by omega) (s.start (Nat.le_refl _) (Nat.le_refl _)) s.target.root.up
    by_cases early : n<N m
    · exact side_early hm (by omega) early s
    have late : N m≤n := by omega
    have ⟨hn,_,_,_,_⟩ := late_indices hm late
    have init := s.start (Nat.le_refl _) kn
    have small : ∃ a, 8≤a ∧ a<n ∧ dot a v=dot n v := by
      by_cases z : v n=0
      · have e := dot_step v (n-1)
        rw [show n-1+1=n by omega,z,Int.zero_mul,Int.add_zero] at e
        exact ⟨n-1,by omega,by omega,e.symm⟩
      by_cases p : 0<v n
      · refine tail_cut hm late init ?_ ?_ p (Or.inl ⟨s.target,s.up 10 (by decide) (by omega)⟩)
        · intro i l u
          have := s.up _ l u; split <;> omega
        · intro i l u
          have h := (s.step i (by omega) u).1
          rw [if_neg (by omega : i≠JungEntry.K m)] at h; omega
      have rev := s.wide
      obtain ⟨a,lo,u,e⟩ := tail_cut hm late init.neg
        (fun i l t => (rev.step i l t).2) (fun i l t => (rev.step i (by omega) t).1)
        (by omega)
        (Or.inr (by rw [negdot,Int.neg_neg]; simpa using s.target))
      rw [negdot,negdot] at e
      exact ⟨a,lo,u,by omega⟩
    obtain ⟨a,lo,u,e⟩ := small
    by_cases before : a≤JungEntry.K m
    · exact anchor_path _ _ lo (init.restrict before) (by rw [e]; exact s.target.root.up)
    exact ih a u (by omega) (s.shorten (by omega) e)

#print axioms late_indices
#print axioms tail_cut
#print axioms side_impossible
end CGGap
