import GapShape
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

theorem cut_row {m p : Nat} {v : Vec} (hv : Free m v) (hp : 4≤p)
    (tm : T (p+1)+1≤g m) (neg : v (T p)= -1)
    (pos : ∀ j, T (p+1)+1≤j → j≤m → 0<rho v m j)
    (same : ∀ j, T p<j → j≤m → v j=w v m (T (p+1)+1) j) :
    ∀ j, T (p+1)<j → j≤T (p+1+1) → rho v m j=1 := by
  let a := T p
  let b := T (p+1)
  let d := T (p+1+1)
  have ca : c b=d := c_tri (by omega)
  have ba : b=a+p+1 := tri_step p
  have db : d=b+(p+1)+1 := tri_step (p+1)
  have pb : 3≤a := tri_lower (by omega)
  change b+1≤g m at tm
  change v a= -1 at neg
  have dm : d<m := by
    by_cases h : m≤c b
    · have := max_iff.mp h; omega
    · omega
  have lb (i : Nat) (l : a≤i) (u : i≤b) : v a - (i:Int)+a ≤ v i := by
    induction l with
    | refl => omega
    | @step i il ih =>
      change a≤i at il
      change v a-((i+1:Nat):Int)+a≤v (i+1)
      have e := ih (by omega)
      have := (hv.step i (by omega) (by omega)).2
      omega
  have low := lb b (by omega) (by omega)
  have val := same b (by change a<b; omega) (by omega)
  rw [below_front v m (b+1) b (by omega),ca,Nat.min_eq_right (by omega : d≤m),
    Nat.min_eq_left (by omega : b+1-1≤d),Nat.add_sub_cancel] at val
  let f : Vec := fun j => rho v m j - 1
  have tot (n : Nat) : total f n=total (rho v m) n-(n:Int) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [total,total,ih]; unfold f; omega
  have monoF (i k : Nat) (lo : b≤i) (le : i≤k) (up : k≤d) :
      total f i≤total f k := by
    induction le with
    | refl => omega
    | @step k hk ih =>
      change i≤k at hk
      have p1 := ih (by omega)
      have p2 := pos (k+1) (by change b+1≤k+1; omega) (by omega)
      rw [total]; unfold f at *; omega
  intro j l u
  change b<j at l
  change j≤d at u
  have m1 := monoF b (j-1) (by omega) (by omega) (by omega)
  have m2 := monoF j d (by omega) (by omega) (by omega)
  have m3 := tot b
  have m4 := tot d
  have step := total.eq_2 f (j-1)
  rw [show (j-1).succ=j by omega,show j-1+1=j by omega] at step
  have pp := pos j l (by omega)
  change total f j=total f (j-1)+(rho v m j-1) at step
  omega

/-- If a row begins with two corrections at least two, then the first
correction in the preceding row is at least two (provided its predecessor is
positive). At the triangle there are two newly included corrections. -/
theorem first_two {m b : Nat} {v : Vec} (hv : Free m v)
    (hb : 2≤b) (inrange : T (b+1)+2≤m)
    (prev : 0≤rho v m (T b))
    (first : 2≤rho v m (T (b+1)+1)) (second : 2≤rho v m (T (b+1)+2)) :
    2≤rho v m (T b+1) := by
  have a := tri_step b
  have t := tri_lower hb
  have c1 := c_tri (by omega : 1≤b)
  have c2 : c (T b+1)=T (b+1)+2 := c_interior b 0 (by omega)
  have e := inc2 v (by omega : T b≤T (b+1)) inrange c1 c2
  have z := (hv.step (T b) (by omega) (by omega)).2
  rw [e] at z
  omega

theorem inner_eq {m b h : Nat} (v : Vec)
    (hb : 2≤b) (hl : 1≤h) (hu : h≤b)
    (inrange : T (b+1)+2+h ≤ m) :
    v (T b+h)-v (T b+h+1)=rho v m (T b+h)-2*rho v m (T b+h+1)+
      rho v m (T (b+1)+2+h) := by
  have a := tri_step b
  have c1 := c_interior b (h-1) (by omega)
  have c2 := c_interior b h hu
  rw [show T b+1+(h-1)=T b+h by omega,
    show T (b+1)+2+(h-1)=T (b+1)+1+h by omega] at c1
  rw [show T b+1+h=T b+h+1 by omega,
    show T (b+1)+2+h=T (b+1)+1+h+1 by omega] at c2
  have e := inc1 v (by omega : T b+h≤T (b+1)+1+h)
    (by omega : T (b+1)+1+h+1≤m) c1 c2
  rwa [show T (b+1)+1+h+1=T (b+1)+2+h by omega] at e

def TwoRun (v : Vec) (m b len : Nat) : Prop :=
  ∀ j, 1≤j → j≤len → 2≤rho v m (T b+j)

theorem run_back {m b l : Nat} {v : Vec} (hv : Free m v)
    (hb : 2≤b) (hl : l≤b+1) (inrange : T (b+1)+(l+1)≤m)
    (prev : 0≤rho v m (T b)) (run : TwoRun v m (b+1) (l+1)) :
    TwoRun v m b l := by
  intro j hj jle
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases z : j=0
    · subst j
      exact first_two hv hb (by omega) prev (run 1 (by decide) (by omega))
        (run 2 (by decide) (by omega))
    have earlier := ih (by omega) (by omega)
    have child := run (j+2) (by omega) (by omega)
    rw [show T (b+1)+(j+2)=T (b+1)+2+j by omega] at child
    have e := inner_eq v hb (by omega : 1≤j) (by omega) (by omega : T (b+1)+2+j≤m)
    have a := tri_step b
    have z := (hv.step (T b+j) (by omega) (by omega)).2
    rw [e] at z
    rw [show T b+(j+1)=T b+j+1 by omega]
    omega

theorem run_length {m p b l : Nat} {v : Vec} (hv : Free m v)
    (hp : 4≤p) (pb : p+1≤b) (hl : l≤b+1) (inrange : T b+l≤m)
    (pos : ∀ j, T (p+1)≤j → j≤m → 0≤rho v m j)
    (ones : ∀ j, T (p+1)<j → j≤T (p+1+1) → rho v m j=1)
    (run : TwoRun v m b l) : p+1+l≤b := by
  induction b generalizing l with
  | zero => omega
  | succ b ih =>
    by_cases small : l=0
    · omega
    by_cases edge : b=p
    · subst b
      have z := ones (T (p+1)+1) (by omega) (by have := tri_step (p+1); omega)
      have big := run 1 (by decide) (by omega)
      omega
    have a := tri_step b
    have hA := tri_mono (by omega : p+1≤b)
    have pred := pos (T b) (by omega) (by omega)
    cases l with
    | zero => omega
    | succ l =>
      have down := run_back hv (by omega : 2≤b) (by omega : l≤b+1)
        (by omega) pred run
      have := ih (by omega) (by omega : l≤b+1) (by omega) down
      omega

#print axioms cut_row
#print axioms run_length
end CGGap
