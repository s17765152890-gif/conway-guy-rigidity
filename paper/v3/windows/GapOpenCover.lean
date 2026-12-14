import GapOpenBounds
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

def LinkedSteps (n : Nat) (v : Vec) :=
  ∀ j, 15<j → j<n → v j-v (j+1)≤ -2 →
    (v 15-v 16≤ -1 ∧ ∀ i, 15≤i → i<j → v i-v (i+1)≤0)

theorem openTest_complete {n : Nat} {v : Vec} (front : Path 10 v)
    (bias : v 1=2) (up : ∀ i, 1≤i → i<n → v i-v (i+1)≤1)
    (linked : Bool) (prior : linked=true → LinkedSteps n v)
    (k : Nat) (le : 10+k≤n) (active : Bool)
    (flag : active=true → linked=true ∧ ∃ j, 10+k≤j ∧ j<n ∧ v j-v (j+1)≤ -2 ∧ 15<j) :
    openTest linked k (openQ (10+k) v).toNat (openD (10+k) v).toNat active=true := by
  have bounds (i : Nat) (hi : 10≤i) (h : i≤n) :=
    open_bounds (by omega : 3≤i) front.fixed bias (fun j l u => up j l (by omega))
  induction k generalizing active with
  | zero =>
    have z := inverse_encode (by decide : 3≤10) (show Free 10 (fun i => -v i) from
        ⟨front.neg.fixed,front.neg.step⟩)
    rw [negdot,Int.neg_mul] at z
    obtain ⟨x,y,_⟩ := bounds 10 (by decide) le
    change shortTest 10 ((openQ 10 v).toNat:Int) ((openD 10 v).toNat:Int)=true
    rw [Int.toNat_of_nonneg x,Int.toNat_of_nonneg y]
    apply shortTest_complete
    apply z.change
    · unfold openQ retained; omega
    · unfold openD; omega
  | succ k ih =>
    change 10+k+1≤n at le
    obtain ⟨x,y,w⟩ := bounds (10+k+1) (by omega) le
    obtain ⟨x',y',_⟩ := bounds (10+k) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at w
    have lim : ¬(openD (10+k+1) v).toNat*cgU (10+k)<(openQ (10+k+1) v).toNat := by
      apply Nat.not_lt.mpr
      apply Int.ofNat_le.mp
      rw [Int.natCast_mul,Int.toNat_of_nonneg x,Int.toNat_of_nonneg y]
      exact w
    let e := (1-(v (10+k)-v (10+k+1))).toNat
    have up' := up (10+k) (by omega) (by omega)
    have eval : (e:Int)=1-(v (10+k)-v (10+k+1)) := Int.toNat_of_nonneg (by omega)
    obtain ⟨a,b⟩ := open_step (by omega : 3≤10+k) v
    rw [←eval] at a
    have eq : (openQ (10+k+1) v).toNat=(openQ (10+k) v).toNat+e*cgU (10+k) := by
      apply Int.ofNat_inj.mp
      rw [Int.toNat_of_nonneg y,Int.natCast_add,Int.toNat_of_nonneg y',Int.natCast_mul]; exact a
    have ct : (openD (10+k+1) v).toNat=(openD (10+k) v).toNat+e := by omega
    change openTest linked (k+1) (openQ (10+k+1) v).toNat (openD (10+k+1) v).toNat active=true
    rw [openTest]
    dsimp only
    rw [if_neg lim]
    apply seek_of (i:=e) (by omega)
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    refine ⟨⟨?_,by omega⟩,?_⟩
    · cases active with
      | false => exact Or.inl rfl
      | true =>
        obtain ⟨h,j,l,u,d,r⟩ := flag rfl
        obtain ⟨p,q⟩ := prior h j r u d
        by_cases early : 10+k<15
        · exact Or.inr (Or.inl early)
        have := q (10+k) (by omega) (by omega)
        refine Or.inr (Or.inr ⟨by omega,?_⟩)
        intro e'
        rw [e',show 15+1=16 by decide] at eval
        omega
    · rw [eq,ct,Nat.add_sub_cancel,Nat.add_sub_cancel]
      apply ih (by omega)
      intro h
      simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
      rcases h with h|⟨h,j,r⟩
      · obtain ⟨p,j,l,u,d,a⟩ := flag h
        exact ⟨p,j,by omega,u,d,a⟩
      · exact ⟨h,10+k,by omega,by omega,by omega,j⟩

theorem open_complete {n : Nat} {v : Vec} (front : Path 10 v) (hn : 15≤n)
    (bias : v 1=2) (up : ∀ i, 1≤i → i<n → v i-v (i+1)≤1) (s : dot n v=50)
    (linked : Bool) (prior : linked=true → LinkedSteps n v) :
    opensAt n (v n) linked=true := by
  have h := openTest_complete front bias up linked prior (n-10) (by omega) false (by simp)
  rw [Nat.add_sub_of_le (by omega : 10≤n)] at h
  unfold openQ at h
  rwa [s] at h

#print axioms openTest_complete
#print axioms open_complete
end CGGap
