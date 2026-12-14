import Window
import SuffixBridge

namespace BohmanElim
open BohmanWindow ConwayGuy

abbrev Vec := Nat → Int

/-- Coordinates 1 through n. Coordinate zero is the virtual smoothness endpoint. -/
def total (f : Vec) : Nat → Int
  | 0 => 0
  | n+1 => total f n + f (n+1)

theorem total_congr {f h : Vec} {n : Nat} (eq : ∀ j, 1≤j → j≤n → f j=h j) :
    total f n=total h n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,ih (fun j a b => eq j a (by omega)),eq _ (by omega) (by omega)]

theorem total_lin (f h : Vec) (a : Int) (n : Nat) :
    total (fun j => f j+a*h j) n=total f n+a*total h n := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih,Int.mul_add]; omega

theorem cut (f : Vec) (p n : Nat) :
    total (fun j => if j≤p then f j else 0) n=total f (min n p) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih]
    by_cases e : n+1≤p
    · simp [e,Nat.min_eq_left (by omega : n≤p),Nat.min_eq_left e,total]
    · simp [e,Nat.min_eq_right (by omega : p≤n),Nat.min_eq_right (by omega : p≤n+1)]

def d (j : Nat) : Int := (cgU j : Int)-cgU (j-1)
def dot (n : Nat) (v : Vec) := total (fun j => v j*d j) n
def x (i j : Nat) : Int := if j=i then 1 else if g i≤j ∧ j<i then -1 else 0

theorem d_prefix (n : Nat) : total d n=(cgU n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total,d,ih]; omega

theorem x_orthogonal {i m : Nat} (hi : 2≤i) (hm : i≤m) : dot m (x i)=0 := by
  have hb := bounds hi
  have hR := cgR_le hi
  have hR2 := cgR_ge_two hi
  have gp : g i-1=cgP i := by simp [g,b,cgP,show ¬i<2 by omega]; omega
  have gp' : 1≤g i ∧ g i<i := by unfold g; omega
  let F (k j : Nat) := if j≤k then d j else 0
  have repr : dot m (x i) =
      total (fun j => F (g i-1) j + (-2)*(F (i-1) j) + 1*F i j) m := by
    apply total_congr
    intro j hj _
    simp only [x,F]; (repeat' split) <;> omega
  rw [repr,total_lin,total_lin]
  simp only [F,cut,Nat.min_eq_right (by omega : g i-1≤m),
    Nat.min_eq_right (by omega : i-1≤m),Nat.min_eq_right hm,d_prefix,gp]
  rw [Nat.min_eq_right (by omega : cgP i≤m)]
  have := cgU_rec_add hi
  omega

/-- Starting one step beyond m with zero makes the terminal update rho_m=v(m). -/
def w (v : Vec) (m t : Nat) : Vec :=
  if t≤m then
    let prev := w v m (t+1)
    fun j => prev j+(v t-prev t)*x t j
  else fun _ => 0
termination_by m+1-t

def rho (v : Vec) (m t : Nat) := v t-w v m (t+1) t

theorem update {m t : Nat} (v : Vec) (h : t≤m) (j : Nat) :
    w v m t j=w v m (t+1) j+rho v m t*x t j := by
  rw [w,if_pos h]; rfl

theorem terminal {m t : Nat} (v : Vec) (h : m<t) : w v m t=fun _ => 0 := by
  rw [w,if_neg (by omega)]

theorem right_agreement (v : Vec) {m t j : Nat} (lo : t≤j) (hi : j≤m) :
    w v m t j=v j := by
  rw [update v (by omega)]
  by_cases e : j=t
  · subst j; simp [rho,x]; omega
  · simp [x,e,show ¬j<t by omega,right_agreement v (by omega : t+1≤j) hi]
termination_by m+1-t

theorem w_dot (v : Vec) (m t : Nat) (ht : 2≤t) : dot m (w v m t)=0 := by
  by_cases h : t≤m
  · have lin : dot m (w v m t)=dot m (w v m (t+1))+rho v m t*dot m (x t) := by
      unfold dot
      rw [← total_lin]
      apply total_congr
      intro j _ _
      rw [update v h,Int.add_mul,Int.mul_assoc]
    rw [lin,x_orthogonal ht h,w_dot v m (t+1) (by omega)]; simp
  · rw [terminal v (by omega)]
    unfold dot
    induction m with
    | zero => rfl
    | succ m ih => simp only [total,Int.zero_mul,Int.add_zero] at *; exact ih (by omega)
termination_by m+1-t

theorem update_preserves_dot (v : Vec) {m t : Nat} (ht : 2≤t) :
    dot m (w v m t)=dot m (w v m (t+1)) := by
  rw [w_dot v m t ht,w_dot v m (t+1) (by omega)]

/-- Below the elimination frontier the coefficients contribute a truncated interval sum. -/
theorem below_front (v : Vec) (m t s : Nat) (hs : s<t) :
    let K := min m (c s)
    w v m t s = total (rho v m) (min (t-1) K) - total (rho v m) K := by
  let K := min m (c s)
  change w v m t s=total _ (min (t-1) K)-total _ K
  by_cases ht : t≤m
  · rw [update v ht,below_front v m (t+1) s (by omega)]
    change (total _ (min t K)-total _ K)+rho v m t*x t s=_
    by_cases he : t≤c s
    · have hg := max_iff.mp he
      have tk : t≤K := Nat.le_min.mpr ⟨ht,he⟩
      rw [Nat.min_eq_left tk,Nat.min_eq_left (by omega : t-1≤K)]
      have sumstep := show total (rho v m) ((t-1)+1)=_ from total.eq_2 ..
      rw [show t-1+1=t by omega] at sumstep
      simp only [x,if_neg (by omega : s≠t),if_pos (And.intro hg hs),Int.mul_neg,Int.mul_one]
      omega
    · have hg : ¬g t≤s := fun h => he (max_iff.mpr h)
      have ck : K≤c s := Nat.min_le_right _ _
      simp [x,show s≠t by omega,hg,Nat.min_eq_right (by omega : K≤t),
        Nat.min_eq_right (by omega : K≤t-1)]
  · have km : K≤m := Nat.min_le_left _ _
    rw [terminal v (by omega),Nat.min_eq_right (by omega : K≤t-1)]
    simp
termination_by m+1-t

/-- Smoothness includes the first step from the virtual zero coordinate. -/
def Smooth (m : Nat) (z : Vec) := z 0=0 ∧
  ∀ s, s<m → -1≤z (s+1)-z s ∧ z (s+1)-z s≤1

/-- Both new indices p-1 and p lie in the positive interval [t,m]. -/
theorem drop_pair (v : Vec) {m t s p : Nat} (left : s+1<t)
    (lo : t<p) (hi : p≤m) (old : c s=p-2) (newEnd : c (s+1)=p)
    (ht : 2≤t) (pos : ∀ j, t≤j → j≤m → 0<rho v m j) :
    w v m t (s+1)≤w v m t s-2 := by
  rw [below_front v m t _ left,below_front v m t s (by omega),old,newEnd]
  simp only [Nat.min_eq_right hi,Nat.min_eq_right (by omega : p-2≤m),
    Nat.min_eq_left (by omega : t-1≤p),Nat.min_eq_left (by omega : t-1≤p-2)]
  have a := pos (p-1) (by omega) (by omega)
  have bpos := pos p (by omega) hi
  have h1 : total (rho v m) ((p-2)+1)=total (rho v m) (p-2)+rho v m ((p-2)+1) := rfl
  have h2 : total (rho v m) ((p-2)+1+1)=total (rho v m) ((p-2)+1)+rho v m ((p-2)+1+1) := rfl
  rw [show p-2+1+1=p by omega,show p-2+1=p-1 by omega] at h2
  rw [show p-2+1=p-1 by omega] at h1
  omega

theorem jump_in_range {m t : Nat} (ht : 3≤t) (hm : t≤g m) :
    ∃ s p, g t-1≤s ∧ s+1<t ∧ t<p ∧ p≤m ∧ c s=p-2 ∧ c (s+1)=p := by
  let k := b t
  have kp : 1≤k := (bounds (by omega : 2≤t)).1
  have hblock := (block kp).mp (show b t=k from rfl)
  have hk : 2≤k := by
    have hmono := cgR_mono (by decide : 2≤3) ht
    change 2≤b t
    simp only [b,if_neg (by omega : ¬t<2)]
    have : cgR 3=3 := by decide
    omega
  let p := start (k+1)
  have next := start_succ kp
  have next2 := start_succ (by omega : 1≤k+1)
  have bp : b p=k+1 := (block (by omega)).mpr ⟨Nat.le_refl _,by dsimp [p]; omega⟩
  have low := start_lower kp
  have gp : g p=start k-1 := by unfold g; rw [bp]; dsimp [p]; omega
  have tp : t<p := hblock.2
  have gps : 1≤g p ∧ g p<t := by omega
  have pm : p≤m := by
    by_cases e : p≤m
    · exact e
    · have := mono (show m≤p by omega); omega
  have jump := double_jump hk
  change c (g p-1)=p-2 ∧ c (g p)=p at jump
  have gt := mono (Nat.le_of_lt tp)
  exact ⟨g p-1,p,by omega,by omega,tp,pm,jump.1,by rw [show g p-1+1=g p by omega]; exact jump.2⟩

theorem upper_edge (v : Vec) {m t : Nat} (ht : 2≤t) (tm : t≤m) (gt : g m<t) :
    w v m t t-w v m t (t-1)=2*rho v m t := by
  have a : m≤c t := max_iff.mpr (by omega)
  have b' : m≤c (t-1) := max_iff.mpr (by omega)
  have h := bounds ht
  have gt' : g t≤t-1 := by unfold g; omega
  rw [update v tm,update (j:=t-1) v tm,below_front v m (t+1) t (by omega),
      below_front v m (t+1) (t-1) (by omega)]
  simp only [Nat.min_eq_left a,Nat.min_eq_left b',x,if_true,
    if_neg (by omega : t-1≠t),if_pos (And.intro gt' (by omega : t-1<t)),Int.mul_neg,Int.mul_one]
  omega

theorem small_two (v : Vec) {m : Nat} (hm : 2≤g m)
    (pos : ∀ j, 2≤j → j≤m → 0<rho v m j) : w v m 2 1≤ -2 ∧ w v m 2 0=0 := by
  have h3 : 3≤m := by
    by_cases h : 3≤m
    · exact h
    · have := mono (show m≤2 by omega)
      have : g 2=1 := by decide
      omega
  have c0 : c 0=0 := endpoint (by decide) (by decide)
  have c1 : c 1=3 := endpoint (by decide) (by decide)
  rw [below_front v m 2 1 (by decide),below_front v m 2 0 (by decide),c0,c1,
    Nat.min_eq_right h3,Nat.min_eq_right (Nat.zero_le m)]
  have a := pos 2 (by decide) (by omega)
  have b' := pos 3 (by decide) h3
  change total _ 1 - ((total _ 1 + rho v m 2) + rho v m 3) ≤ -2 ∧ (0:Int)-0=0
  omega

/-- Bohman §2 Claim 2, including t=m and the virtual step 0 to 1. -/
theorem claim2 (v : Vec) {m t : Nat} (ht : 2≤t) (tm : t≤m)
    (pos : ∀ j, t≤j → j≤m → 0<rho v m j) : ¬Smooth m (w v m t) := by
  intro smooth
  by_cases near : g m<t
  · have edge := upper_edge v ht tm near
    have h := (smooth.2 (t-1) (by omega)).2
    rw [show t-1+1=t by omega] at h
    have := pos t (Nat.le_refl _) tm
    omega
  · by_cases small : t=2
    · subst t
      have := small_two v (by omega : 2≤g m) pos
      have h := (smooth.2 0 (by omega)).1
      change -1≤w v m 2 1-w v m 2 0 at h
      omega
    · obtain ⟨s,p,_,left,lo,hi,old,newEnd⟩ := jump_in_range (by omega : 3≤t) (by omega : t≤g m)
      have drop := drop_pair v left lo hi old newEnd ht pos
      have := (smooth.2 s (by omega)).1
      omega

def coords (z : Vec) (a : Nat) : Nat → List Int
  | 0 => []
  | n+1 => z (a+1)::coords z (a+1) n

theorem coords_smooth (z : Vec) (a n : Nat) :
    BohmanAudit.smooth (z a) (coords z a n) ↔
    ∀ s, a≤s → s<a+n → -1≤z (s+1)-z s ∧ z (s+1)-z s≤1 := by
  induction n generalizing a with
  | zero => simp [coords,BohmanAudit.smooth]; intro s lo hi; omega
  | succ n ih =>
    simp only [coords,BohmanAudit.smooth,ih]
    constructor
    · rintro ⟨l,r,tail⟩ s lo hi
      by_cases e : s=a
      · subst s; exact ⟨l,r⟩
      · exact tail s (by omega) (by omega)
    · intro h
      exact ⟨(h a (by omega) (by omega)).1,(h a (by omega) (by omega)).2,
        fun s lo hi => h s (by omega) (by omega)⟩

theorem claim2_list (v : Vec) {m t : Nat} (ht : 2≤t) (tm : t≤m)
    (pos : ∀ j, t≤j → j≤m → 0<rho v m j) :
    ¬BohmanAudit.smooth 0 (coords (w v m t) 0 m) := by
  have c0 : c 0=0 := endpoint (by decide) (by decide)
  have zero : w v m t 0=0 := by rw [below_front v m t 0 (by omega),c0]; simp
  intro hs
  rw [← zero,coords_smooth] at hs
  exact claim2 v ht tm pos ⟨zero,fun s h => hs s (Nat.zero_le _) (by omega)⟩

#print axioms x_orthogonal
#print axioms update
#print axioms update_preserves_dot
#print axioms w_dot
#print axioms right_agreement
#print axioms jump_in_range
#print axioms drop_pair
#print axioms small_two
#print axioms claim2_list
end BohmanElim
