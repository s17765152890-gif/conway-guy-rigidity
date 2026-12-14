import GapOpenCover
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

theorem open_zero : opensAt 15 0 false=false := by decide +kernel

theorem open_lookup {n : Nat} (l : 16≤n) (h : n≤21) : openCheck n=false := by
  rcases (show n=16 ∨ n=17 ∨ n=18 ∨ n=19 ∨ n=20 ∨ n=21 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl
  · exact open16
  · exact open17
  · exact open18
  · exact open19
  · exact open20
  · exact open21

theorem no_minus {n h : Nat} {v : Vec} (ln : 15≤n) (lh : 10≤h) (p : Path h v)
    (bias : v 1=2) (up : ∀ i, 1≤i → i<n → v i-v (i+1)≤1)
    (s : dot n v=50) (sg : g n≤h+1) (neg : v n<0) : False := by
  by_cases short : n≤19
  · have e := (open_end ln p.fixed bias s up).1
    have a := open_complete (p.restrict lh) ln bias up s false (by simp)
    rw [show v n= -1 by omega] at a
    by_cases t : n=15
    · rw [t,open15] at a; contradiction
    have w := open_lookup (by omega : 16≤n) (by omega)
    rw [openCheck,a] at w; contradiction
  have large := mono (by omega : 20≤n)
  change 14≤g n at large
  apply right_anchor (by omega : 19≤n) (Nat.le_refl _) (by omega : 13≤h) p sg up neg
  · intro i a b; rw [show i=n by omega]; omega
  · rw [s,bias]; exact Or.inr (Or.inl ⟨rfl,rfl⟩)

theorem flat_tail {a b h : Nat} {v : Vec} (la : 15≤a) (ab : a≤b) (lh : 10≤h)
    (p : Path h v) (bias : v 1=2) (up : ∀ i, 1≤i → i<b → v i-v (i+1)≤1)
    (s : dot b v=50) (sg : g b≤h+1) (neg : v b≤0)
    (inc : ∀ i, a≤i → i<b → v i-v (i+1)≤0) :
    dot a v=50 ∧ ∀ i, a≤i → i≤b → v i=0 := by
  induction ab with
  | refl =>
    have : 0≤v a := by
      apply Int.not_lt.mp
      exact no_minus la lh p bias up s sg
    exact ⟨s,fun i l u => by rw [show i=a by omega]; omega⟩
  | @step b ab ih =>
    change a≤b at ab
    have e : v (b+1)=0 := by
      have := Int.not_lt.mp (no_minus (by omega : 15≤b+1) lh p bias up s sg)
      change v (b+1)≤0 at neg
      omega
    change dot (b+1) v=50 at s
    rw [dot_step,e,Int.zero_mul,Int.add_zero] at s
    have gd := mono (show b≤b+1 by omega)
    have last := inc b ab (Nat.lt_succ_self _)
    change g (b+1)≤h+1 at sg
    obtain ⟨w,all⟩ := ih (fun i l u => up i l (by omega)) s (by omega) (by omega)
      (fun i l u => inc i l (by omega))
    refine ⟨w,?_⟩
    intro i l u
    by_cases t : i=b+1
    · rwa [t]
    exact all i l (by omega)

theorem short_sign {n : Nat} {v : Vec} (ln : 16≤n) (hi : n≤21) (p : Path 10 v)
    (bias : v 1=2) (up : ∀ i, 1≤i → i<n → v i-v (i+1)≤1)
    (s : dot n v=50) (pr : LinkedSteps n v) (pos : 0<v n) : False := by
  have e := (open_end (by omega) p.fixed bias s up).2
  have head := open_complete p (by omega) bias up s true (fun _ => pr)
  have ok : seek (fun k => opensAt n ((k:Int)+1) true) (2*n)=true := by
    refine seek_of (i:=(v n-1).toNat) (by omega) ?_
    dsimp only
    rwa [show ((v n-1).toNat:Int)+1=v n by omega]
  have z := open_lookup ln hi
  simp [openCheck,ok] at z

#print axioms open_zero
#print axioms open_lookup
#print axioms no_minus
#print axioms flat_tail
#print axioms short_sign
end CGGap
