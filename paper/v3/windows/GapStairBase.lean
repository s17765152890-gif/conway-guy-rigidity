import GapRight
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

/-- Reading the last six steps backwards. 'active' remembers that some
higher step is at most -2, so now positive steps are forbidden. -/
def linkedTest (b : Int) : Nat → Int → Int → Bool → Bool
  | 0, x, w, _ => shortTest 15 (retained 15+w-x*(cgU 15:Int)) (13+b-x)
  | t+1, x, w, active =>
    let j := 15+t+1
    let q := w-x*(cgU j:Int)
    if P j<q ∨ q < -3*P j then false else
      let u := w-x*d j
      (decide (active=false ∨ t≠0) && linkedTest b t x u active) ||
      (decide (active=false) && linkedTest b t (x+1) u active) ||
      linkedTest b t (x-1) u active || linkedTest b t (x-2) u true ||
      (decide (t=0) && linkedTest b t (x-3) u true)

theorem stair_bound {h m : Nat} {v : Vec} (s : Stair h m v) (n : Nat) (le : n≤m) :
    -3*P n≤dot n v-v n*(cgU n:Int) ∧ dot n v-v n*(cgU n:Int)≤P n := by
  induction n with
  | zero => simp [dot,total,cgU_zero,P]
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have p : -3*(cgU n:Int)≤(v n-v (n+1))*(cgU n:Int) ∧
        (v n-v (n+1))*(cgU n:Int)≤cgU n := by
      by_cases e : n=0
      · simp [e,cgU_zero]
      have low : -3≤v n-v (n+1) := by
        by_cases lo : h≤n
        · exact s.low _ lo (by omega)
        have := (s.path.step n (by omega) (by omega)).1; omega
      have x := Int.mul_le_mul_of_nonneg_right (s.up n (by omega) (by omega)) (Int.ofNat_nonneg (cgU n))
      rw [Int.one_mul] at x
      exact ⟨Int.mul_le_mul_of_nonneg_right low (Int.ofNat_nonneg (cgU n)),x⟩
    rw [Int.sub_mul] at p
    rw [dot_step,P,d,Nat.add_sub_cancel,Int.mul_sub]; omega


theorem linkedTest_complete {v : Vec} (s : Stair 15 21 v) (t : Nat) (lim : t≤6)
    (active : Bool) (mark : active=true → ∃ j, 15+t≤j ∧ j<21 ∧ v j-v (j+1)≤ -2) :
    linkedTest (v 1) t (v (15+t)) (dot (15+t) v) active=true := by
  induction t generalizing active with
  | zero =>
    have z := inverse_encode (by decide : 3≤15) (show Free 15 v from ⟨s.path.fixed,s.path.step⟩)
    change shortTest 15 (retained 15+dot 15 v-v 15*(cgU 15:Int)) (13+v 1-v 15)=true
    apply shortTest_complete
    apply z.change rfl
    omega
  | succ t ih =>
    have hb := stair_bound s (15+t+1) (by omega)
    have lo := s.low (15+t) (by omega) (by omega)
    have hi := s.up (15+t) (by omega) (by omega)
    have prev := ih (by omega) active (fun z => by
      obtain ⟨j,lo,up,y⟩ := mark z
      exact ⟨j,by omega,up,y⟩)
    have next (h : v (15+t)-v (15+t+1)≤ -2) :=
      ih (by omega) true (fun _ => ⟨15+t,by omega,by omega,h⟩)
    have bd (ha : active=true) :
        v (15+t)-v (15+t+1)≤0 ∧ (t=0 → v (15+t)-v (15+t+1)≤ -1) := by
      obtain ⟨j,l,u,lt⟩ := mark ha
      have p := s.prior j (by omega) u lt
      exact ⟨p.2 (15+t) (by omega) (by omega),by rintro rfl; exact p.1⟩
    change linkedTest (v 1) (t+1) (v (15+t+1)) (dot (15+t+1) v) active=true
    rw [linkedTest]
    dsimp only
    rw [if_neg (by omega)]
    have eq : dot (15+t+1) v-v (15+t+1)*d (15+t+1)=dot (15+t) v := by
      rw [dot_step,Int.add_sub_cancel]
    rw [eq]
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    have bound : t=0 ∨ -2≤v (15+t)-v (15+t+1) := by
      by_cases x : t=0
      · exact Or.inl x
      exact Or.inr (s.middle _ (by omega) (by omega))
    rcases (show v (15+t)=v (15+t+1) ∨ v (15+t)=v (15+t+1)+1 ∨
        v (15+t)=v (15+t+1)-1 ∨ v (15+t)=v (15+t+1)-2 ∨
        (t=0 ∧ v (15+t)=v (15+t+1)-3) by omega) with e|e|e|e|⟨a,e⟩
    · left; left; left; left
      refine ⟨?_,by rwa [←e]⟩
      cases active with
      | false => exact Or.inl rfl
      | true => have := (bd rfl).2; right; intro h; have := this h; omega
    · left; left; left; right
      refine ⟨?_,by rwa [←e]⟩
      cases active with
      | false => rfl
      | true => have := (bd rfl).1; omega
    · left; left; right; rwa [←e]
    · left; right; rw [←e]; exact next (by omega)
    · right; refine ⟨a,?_⟩; rw [←e]; exact next (by omega)

set_option maxHeartbeats 6000000 in
theorem linkedCheck {w b : Int} (r : Root w b) : linkedTest b 6 0 w false=false := by
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem stair_bottom {v : Vec} (s : Stair 15 21 v) (e : v 21≤0) (w : Root (dot 21 v) (v 1)) : False := by
  by_cases z : v 21<0
  · exact s.down (by decide) (by decide) w (by decide) z
  have t := linkedTest_complete s 6 (by decide) false (by simp)
  change linkedTest (v 1) 6 (v 21) (dot 21 v) false=true at t
  rw [show v 21=0 by omega,linkedCheck w] at t
  contradiction

#print axioms stair_bound
#print axioms linkedTest_complete
#print axioms linkedCheck
#print axioms stair_bottom
end CGGap
