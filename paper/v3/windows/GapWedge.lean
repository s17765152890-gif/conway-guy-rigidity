import GapOpenRest
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

/-- Partial row between two consecutive triangular boundaries.
The downward increments need no lower bound. -/
structure Wedge (a h n : Nat) (v : Vec) : Prop where
  path : Path a v
  bias : v 1=2
  val : dot n v=50
  up : ∀ i, 1≤i → i<n → v i-v (i+1)≤1
  rise : ∀ i, a≤i → i<h → v i-v (i+1)≤0
  link : ∀ j, h<j → j<n → v j-v (j+1)≤ -2 →
    (v h-v (h+1)≤ -1 ∧ ∀ i, a≤i → i<j → v i-v (i+1)≤0)

theorem Wedge.goal {a h n : Nat} {v : Vec} (s : Wedge a h n v) :
    Anchor (dot n v) (v 1) := by
  rw [s.val,s.bias]; exact Or.inr (Or.inl ⟨rfl,rfl⟩)

theorem Wedge.pop {a h n : Nat} {v : Vec} (s : Wedge a h (n+1) v)
    (e : v (n+1)=0) : Wedge a h n v := by
  have w := s.val
  rw [dot_step,e,Int.zero_mul,Int.add_zero] at w
  exact ⟨s.path,s.bias,w,fun i l u => s.up i l (by omega),s.rise,
    fun i l u => s.link i l (by omega)⟩

/-- A nonpositive end with a monotonically increasing suffix is flat.
At the left triangular endpoint that makes the entire problem ordinary. -/
theorem Wedge.left {a h : Nat} {v : Vec} (la : 15≤a) (ah : a≤h) (gd : g h≤a+1)
    (s : Wedge a h h v) : 0<v h := by
  apply Classical.byContradiction; intro no
  obtain ⟨w,_⟩ := flat_tail la ah (by omega : 10≤a) s.path s.bias s.up s.val gd
    (by omega) s.rise
  apply anchor_path a v (by omega) s.path
  rw [w,s.bias]; exact Or.inr (Or.inl ⟨rfl,rfl⟩)

theorem Wedge.bottom {a n : Nat} {v : Vec} (la : 10≤a) (ah : a≤15) (hn : 15≤n)
    (hi : n≤21) (gd : g n≤a+1) (s : Wedge a 15 n v) :
    0<v 15 ∧ ∀ i, 15<i → i≤n → v i=0 := by
  induction hn with
  | refl =>
    have pos : 0<v 15 := by
      apply Classical.byContradiction; intro no
      have z : v 15=0 := by
        have := Int.not_lt.mp (no_minus (by decide : 15≤15) la s.path s.bias s.up s.val gd)
        omega
      have t := open_complete (s.path.restrict la) (by decide : 15≤15) s.bias s.up s.val
        false (by simp)
      rw [z,open_zero] at t; contradiction
    exact ⟨pos,fun i l u => by omega⟩
  | @step n hn ih =>
    change 15≤n at hn
    change n+1≤21 at hi
    change g (n+1)≤a+1 at gd
    have e : v (n+1)=0 := by
      have neg := Int.not_lt.mp (no_minus (by omega : 15≤n+1) la s.path s.bias s.up s.val gd)
      have link : LinkedSteps (n+1) v := by
        intro j l u d
        have p := s.link j l u d
        exact ⟨p.1,fun i a b => p.2 i (by omega) b⟩
      have pos := Int.not_lt.mp (short_sign (by omega : 16≤n+1) hi
        (s.path.restrict la) s.bias s.up s.val link)
      omega
    have := mono (show n≤n+1 by omega)
    obtain ⟨p,q⟩ := ih (by omega) (by omega) (s.pop e)
    refine ⟨p,?_⟩
    intro i l u
    by_cases z : i=n+1
    · rwa [z]
    exact q i l (by omega)

/-- In an interrupted row, the residual is zero from the disturbed
position a all the way to the interruption, inclusive. -/
theorem flat_front {a b n : Nat} {v : Vec} (la : 15≤a) (ab : a≤b) (lt : b<n)
    (gd : g n≤a+1) (p : Path a v) (bias : v 1=2) (val : dot n v=50)
    (up : ∀ i, 1≤i → i<n → v i-v (i+1)≤1)
    (inc : ∀ i, a≤i → i<b → v i-v (i+1)≤0)
    (neg : rho v n b≤0) (pos : ∀ j, b<j → j≤n → 0<rho v n j) :
    dot a (rest v n b)=50 ∧ ∀ i, a≤i → i≤b → rest v n b i=0 := by
  have lo := mono (by omega : 16≤b+1)
  change 11≤g (b+1) at lo
  let t := min a (g (b+1)-1)
  have ht : 10≤t ∧ t≤a ∧ t<g (b+1) := by unfold t; omega
  obtain ⟨path,first⟩ := rest_fixed (n:=n) (by omega : 3≤t) ht.2.2 (p.restrict ht.2.1)
  have ml := mono (by omega : b≤n)
  have mu := mono (by omega : b≤b+1)
  refine flat_tail la ab ht.1 path (by rw [first,bias]) ?_ (by rw [rest_dot v lt (by omega),val])
    (by unfold t; omega) neg ?_
  · intro i l u
    exact Int.le_trans (rest_change lt pos u).1 (up i l (by omega))
  · intro i l u
    exact Int.le_trans (rest_change lt pos u).1 (inc i l u)

#print axioms Wedge.goal
#print axioms Wedge.pop
#print axioms Wedge.left
#print axioms Wedge.bottom
#print axioms flat_front
end CGGap
