import Claim1
namespace BohmanElim
open BohmanWindow ConwayGuy

theorem dpos {i : Nat} (h : 1≤i) : 0<d i := by
  have := cgU_strictMono (show i-1<i by omega)
  unfold d; omega

theorem fib (n : Nat) : d (n+1)+d (n+2)≤d (n+3) := by
  have hr : 3≤cgR (n+3) := (cgR_ge_iff (by omega) (by decide)).mpr
    (by change 3≤n+3; omega)
  have := cgU_mono (show cgP (n+3)≤n by unfold cgP; omega)
  have := cgU_rec_add (by omega : 2≤n+3)
  simp only [d,show n+3-1=n+2 by omega,show n+2-1=n+1 by omega,Nat.add_sub_cancel] at *
  omega

theorem mass (n : Nat) : total d n≤d (n+2) := by
  induction n with
  | zero => exact Int.le_of_lt (dpos (by decide))
  | succ n ih =>
    rw [total]
    have := fib n
    change _ ≤ d (n+3)
    omega

theorem dot_step (v : Vec) (n : Nat) :
    dot (n+1) v=dot n v+v (n+1)*d (n+1) := rfl

theorem prod_le {a b : Int} {i : Nat} (hi : 1≤i) (h : a≤b) :
    a*d i≤b*d i := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (dpos hi))

/-- Lemma 3 only needs a lower bound on successive increments. -/
theorem low_end (n : Nat) (v : Vec) (fall : ∀ i, i<n → v i≤v (i+1)+1)
    (last : v n≤1) : dot n v<d (n+2)+d (n+3) := by
  induction n generalizing v with
  | zero =>
    change (0:Int)<d 2+d 3
    have := dpos (by decide : 1≤2)
    have := dpos (by decide : 1≤3)
    omega
  | succ n ih =>
    have prev := ih (fun j => v j + (-1)*1)
      (by intro i h; have := fall i (by omega); dsimp; omega)
      (by have := fall n (by omega); dsimp; omega)
    have eq : dot n (fun j => v j + (-1)*1) = dot n v + (-1)*total d n := by
      unfold dot
      rw [← total_lin]
      apply total_congr
      intro j _ _
      simp [Int.add_mul]
    rw [eq] at prev
    have edge := prod_le (by omega : 1≤n+1) last
    rw [Int.one_mul] at edge
    have h := mass (n+1)
    rw [total] at h
    have := fib (n+1)
    simp only [Nat.add_assoc] at h this ⊢
    change d (n+2)+d (n+3)≤d (n+4) at this
    change _ ≤ d (n+3) at h
    change dot (n+1) v < d (n+3)+d (n+4)
    rw [dot_step]
    omega

theorem neg_end (n : Nat) (v : Vec) (fall : ∀ i, i<n → v i≤v (i+1)+1)
    (last : v n<0) : dot n v<d (n+1) := by
  cases n with
  | zero => exact dpos (by decide)
  | succ n =>
    have hv := fall n (by omega)
    have edge := prod_le (by omega : 1≤n+1) (show v (n+1)≤ -1 by omega)
    rw [Int.neg_one_mul] at edge
    rw [dot_step]
    cases n with
    | zero =>
      have := dpos (by decide : 1≤1)
      have := dpos (by decide : 1≤2)
      change dot 0 v + v 1*d 1 < d 2
      change v 1*d 1 ≤ -d 1 at edge
      have hz : dot 0 v=0 := rfl
      omega
    | succ k =>
      have hp := fall k (by omega)
      have bound := low_end k v (fun i hi => fall i (by omega)) (by omega)
      have mid := prod_le (by omega : 1≤k+1) (show v (k+1)≤0 by omega)
      rw [Int.zero_mul] at mid
      rw [dot_step]
      change _ + v (k+2)*d (k+2) < d (k+3)
      change v (k+2)*d (k+2) ≤ -d (k+2) at edge
      omega


theorem dmono {a j : Nat} (hj : a≤j) : d a≤d j := by
  induction hj with
  | refl => omega
  | @step k hk ih =>
    match k with
    | 0 => exact Int.le_trans ih (by decide : d 0≤d 1)
    | 1 => exact Int.le_trans ih (by decide : d 1≤d 2)
    | n+2 =>
      have := fib n
      have := dpos (by omega : 1≤n+1)
      change d a≤d (n+3)
      omega

/-- A nonpositive tail either vanishes or costs at least its first weight. -/
theorem tail_cost (z : Vec) {a n : Nat} (h : a≤n)
    (hn : ∀ i, a<i → i≤n → z i≤0) :
    dot n z=dot a z ∨ dot n z≤dot a z-d (a+1) := by
  induction n with
  | zero =>
    have : a=0 := by omega
    subst a; exact Or.inl rfl
  | succ n ih =>
    by_cases eq : a=n+1
    · rw [eq]; exact Or.inl rfl
    rw [dot_step]
    have u := hn (n+1) (by omega) (by omega)
    have prev := ih (by omega) (fun i hi hi' => hn i hi (by omega))
    by_cases e : z (n+1)=0
    · simpa [e] using prev
    · have bound := prod_le (by omega : 1≤n+1) (show z (n+1)≤ -1 by omega)
      rw [Int.neg_one_mul] at bound
      have := dmono (show a+1≤n+1 by omega)
      have := dpos (by omega : 1≤n+1)
      omega

theorem c_inc (i : Nat) : c i<c (i+1) := by
  have h : g (c i)≤i := max_iff.mp (Nat.le_refl _)
  change c i+1≤c (i+1)
  apply max_iff.mpr
  by_cases e : c i=0
  · rw [e]; have := one.2; change g 1≤_; omega
  · have := (step (by omega : 1≤c i)).2.2.2
    omega

theorem sum_inc (f : Vec) {a n : Nat} (h : a<n)
    (pos : ∀ j, a<j → j≤n → 0<f j) : total f a<total f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    have := pos (n+1) h (Nat.le_refl _)
    by_cases e : a=n
    · subst a; omega
    · have := ih (by omega) (fun j lo hi => pos j lo (by omega))
      omega

theorem front_zero (v : Vec) {m t i : Nat} (h : i<g t) : w v m t i=0 := by
  have hc : c i<t := by
    by_cases e : t≤c i
    · have := max_iff.mp e; omega
    · omega
  have ht : i<t := by unfold g at h; omega
  rw [below_front v m t i ht,Nat.min_eq_right (by omega : min m (c i)≤t-1)]
  omega

theorem front_fall (v : Vec) {m t i : Nat} (tm : t≤g m)
    (lo : g t≤i+1) (hi : i+1<t)
    (pos : ∀ j, t≤j → j≤m → 0<rho v m j) :
    w v m t (i+1)<w v m t i := by
  have upper : c (i+1)<m := by
    by_cases e : m≤c (i+1)
    · have := max_iff.mp e; omega
    · omega
  have lower := max_iff.mpr lo
  have inc := c_inc i
  rw [below_front v m t (i+1) hi,below_front v m t i (by omega)]
  rw [Nat.min_eq_right (by omega : c (i+1)≤m),Nat.min_eq_right (by omega : c i≤m),
    Nat.min_eq_left (by omega : t-1≤c (i+1))]
  by_cases e : t≤c i
  · rw [Nat.min_eq_left (by omega : t-1≤c i)]
    have := sum_inc (rho v m) inc (fun j a b => pos j (by omega) (by omega))
    omega
  · rw [Nat.min_eq_right (by omega : c i≤t-1)]
    have := sum_inc (rho v m) (by omega : t-1<c (i+1)) (fun j a b => pos j (by omega) (by omega))
    omega


theorem chain {z : Vec} {a b : Nat} (h : a≤b)
    (inc : ∀ i, a≤i → i<b → z i≤z (i+1)) : z a≤z b := by
  induction b with
  | zero =>
    have : a=0 := by omega
    subst a; omega
  | succ b ih =>
    by_cases e : a=b+1
    · subst a; omega
    · have := ih (by omega) (fun i lo hi => inc i lo (by omega))
      have := inc b (by omega) (by omega)
      omega

def Prior (m : Nat) := ∀ n, n<m → ∀ y : Vec, Smooth n y → y n≠0 → dot n y≠0

theorem stop (v : Vec) {m t : Nat} (ih : Prior m) (hs : Smooth m v)
    (ht : 3≤t) (tm : t≤g m) (bad : rho v m (t-1)≤0)
    (pos : ∀ j, t≤j → j≤m → 0<rho v m j) : dot m v≠0 := by
  let a := g t-1
  let z : Vec := fun j => v j-w v m t j
  have bt := bounds (by omega : 2≤t)
  have ha : a<g t ∧ a<t := by unfold a g; omega
  have mt : t≤m := by unfold g at tm; omega
  have same (i : Nat) (h : i≤a) : z i=v i := by
    dsimp [z]; rw [front_zero v (by omega : i<g t)]; omega
  have edge : z (t-1)≤0 := by
    unfold rho at bad
    rw [show t-1+1=t by omega] at bad
    exact bad
  have inc (i : Nat) (lo : a≤i) (hi : i<t-1) : z i≤z (i+1) := by
    have := front_fall v tm (by unfold a at lo; omega : g t≤i+1) (by omega) pos
    have := (hs.2 i (by omega)).1
    dsimp [z]; omega
  have nonpos (i : Nat) (lo : a≤i) (hi : i≤m) : z i≤0 := by
    by_cases e : t≤i
    · dsimp [z]; rw [right_agreement v e hi]; omega
    · exact Int.le_trans (chain (by omega : i≤t-1) (fun j l r => inc j (by omega) r)) edge
  obtain ⟨s,p,left,r,lo,hi,old,newEnd⟩ := jump_in_range ht tm
  have strict : z s<z (s+1) := by
    have := drop_pair v r lo hi old newEnd (by omega) pos
    have := (hs.2 s (by omega)).1
    dsimp [z]; omega
  have neg : z a<0 := by
    have := chain (z:=z) (show a≤s from left) (fun j l u => inc j l (by omega))
    have := nonpos (s+1) (by unfold a; omega) (by omega)
    change a≤s at left
    omega
  have smooth : Smooth a z := by
    refine ⟨by rw [same 0 (by omega),hs.1],?_⟩
    intro i h
    rw [same i (by omega),same (i+1) (by omega)]
    exact hs.2 i (by omega)
  have eq : dot m z=dot m v := by
    have lin : dot m z=dot m v+(-1)*dot m (w v m t) := by
      unfold dot
      rw [← total_lin]
      apply total_congr
      intro j _ _
      simp [z,Int.add_mul,Int.sub_eq_add_neg,Int.neg_mul]
    rw [lin,w_dot v m t (by omega)]; simp
  rw [← eq]
  rcases tail_cost z (by omega : a≤m) (fun i l u => nonpos i (by omega) u) with e | cost
  · rw [e]; exact ih a (by omega) z smooth (by omega)
  · have := neg_end a z (fun i h => by have := (smooth.2 i h).1; omega) neg
    omega


theorem last_bad (f : Vec) {m i : Nat} (hi : i≤m) (bad : f i≤0) :
    ∃ k, i≤k ∧ k≤m ∧ f k≤0 ∧ ∀ j, k<j → j≤m → 0<f j := by
  induction m with
  | zero => exact ⟨i,by omega,hi,bad,by intros; omega⟩
  | succ m ih =>
    by_cases e : f (m+1)≤0
    · exact ⟨m+1,hi,by omega,e,by intros; omega⟩
    · have im : i≤m := by
        by_cases h : i=m+1
        · subst i; contradiction
        · omega
      obtain ⟨k,l,u,bk,pos⟩ := ih im
      refine ⟨k,l,by omega,bk,?_⟩
      intro j a b
      by_cases h : j=m+1
      · subst j; omega
      · exact pos j a (by omega)

theorem claim3 (v : Vec) {m : Nat} (ih : Prior m) (hs : Smooth m v)
    (hm : 0<v m) (bad : ∃ i, 2≤i ∧ i≤m ∧ rho v m i≤0) : dot m v≠0 := by
  obtain ⟨i,lo,hi,neg⟩ := bad
  obtain ⟨k,l,u,bk,pos⟩ := last_bad (rho v m) hi neg
  have kg : k<g m := by
    by_cases e : g m≤k
    · have := claim1 v hs hm u e; omega
    · omega
  exact stop v (t:=k+1) ih hs (by omega) kg bk pos

#print axioms claim3


theorem positive_end (v : Vec) {m : Nat} (ih : Prior m) (hs : Smooth m v)
    (hm : 0<v m) : dot m v≠0 := by
  by_cases bad : ∃ i, 2≤i ∧ i≤m ∧ rho v m i≤0
  · exact claim3 v ih hs hm bad
  have pos (i : Nat) (l : 2≤i) (u : i≤m) : 0<rho v m i := by
    by_cases e : rho v m i≤0
    · exact False.elim (bad ⟨i,l,u,e⟩)
    · omega
  have h0 := hs.1
  have h1 : 1≤m := by
    by_cases e : m=0
    · subst m; omega
    · omega
  by_cases e : m=1
  · subst m
    rw [dot_step]
    change (0:Int)+v 1*1≠0
    omega
  intro zero
  have eq (n : Nat) (lo : 1≤n) (u : n≤m) :
      dot n v-dot n (w v m 2)=v 1-w v m 2 1 := by
    induction n with
    | zero => omega
    | succ n ih' =>
      by_cases en : n=0
      · subst n
        change (0:Int)+v 1*1-(0+w v m 2 1*1)=_
        omega
      · rw [dot_step,dot_step,right_agreement v (by omega : 2≤n+1) u]
        have := ih' (by omega) (by omega)
        omega
  have first := eq m h1 (Nat.le_refl _)
  rw [zero,w_dot v m 2 (by decide)] at first
  apply claim2 v (by decide : 2≤2) (by omega) pos
  have wz : w v m 2 0=0 := front_zero v (by decide)
  have agree (j : Nat) (hj : j≤m) : w v m 2 j=v j := by
    by_cases h : 2≤j
    · exact right_agreement v h hj
    · by_cases z : j=0
      · subst j; omega
      · rw [show j=1 by omega]; omega
  refine ⟨wz,?_⟩
  intro i hi
  rw [agree i (by omega),agree (i+1) hi]
  exact hs.2 i hi

theorem signed_end (m : Nat) (v : Vec) (hs : Smooth m v) (nz : v m≠0) :
    dot m v≠0 := by
  induction m using Nat.strongRecOn generalizing v with
  | ind m ih =>
    have prev : Prior m := fun n h y hy ne => ih n h y hy ne
    by_cases e : 0<v m
    · exact positive_end v prev hs e
    have sm : Smooth m (fun j => -v j) := by
      refine ⟨by simp [hs.1],?_⟩
      intro i hi
      have := hs.2 i hi
      dsimp; omega
    have ne := positive_end _ prev sm (by omega)
    have eq (n : Nat) : dot n (fun j => -v j) = -dot n v := by
      induction n with
      | zero => rfl
      | succ n h => rw [dot_step,dot_step,h,Int.neg_mul]; omega
    rw [eq] at ne
    omega

#print axioms signed_end


theorem smooth_kernel {m : Nat} (v : Vec) (hs : Smooth m v) (zero : dot m v=0) :
    ∀ i, i≤m → v i=0 := by
  induction m with
  | zero =>
    intro i h
    rw [show i=0 by omega]; exact hs.1
  | succ n ih =>
    have last : v (n+1)=0 := by
      by_cases e : v (n+1)=0
      · exact e
      · exact False.elim (signed_end (n+1) v hs e zero)
    rw [dot_step,last,Int.zero_mul,Int.add_zero] at zero
    intro i hi
    by_cases e : i=n+1
    · rw [e,last]
    · exact ih ⟨hs.1,fun j h => hs.2 j (by omega)⟩ zero i (by omega)

theorem coords_dot (v : Vec) (a n : Nat) :
    BohmanAudit.dot (coords v a n) (BohmanAudit.deltas (fun j => (cgU j : Int)) a n) =
      dot (a+n) v-dot a v := by
  induction n generalizing a with
  | zero => simp [coords,BohmanAudit.dot]
  | succ n ih =>
    simp only [coords,BohmanAudit.deltas,BohmanAudit.dot,ih,show a+1+n=a+(n+1) by omega]
    rw [dot_step v a]
    simp only [d,Nat.add_sub_cancel]
    omega

theorem realize (l : List Int) (a : Nat) (x : Int) :
    ∃ v : Vec, v a=x ∧ coords v a l.length=l := by
  induction l generalizing a x with
  | nil => exact ⟨fun _ => x,rfl,rfl⟩
  | cons b l ih =>
    obtain ⟨u,h,hu⟩ := ih (a+1) b
    let v : Vec := fun j => if j=a then x else u j
    have same (n k : Nat) (hk : a≤k) : coords v k n=coords u k n := by
      induction n generalizing k with
      | zero => rfl
      | succ n ind =>
        rw [coords,coords,ind _ (by omega)]
        simp [v,show k+1≠a by omega]
    exact ⟨v,by simp [v],by rw [same _ _ (by omega),List.length_cons,coords,h,hu]⟩

theorem row_free (n : Nat) :
    ¬∃ e : List Int, e.length=n ∧ (∀ x∈e, BohmanAudit.step x) ∧
      (∃ x∈e, x≠0) ∧ BohmanAudit.dot e
        (BohmanAudit.rowFrom (fun j => (cgU j : Int)) 0 n n)=0 := by
  let u : Nat → Int := fun j => cgU j
  have len (k a : Nat) : (BohmanAudit.deltas u a k).length=k := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih => simp [BohmanAudit.deltas,ih]
  have row := BohmanAudit.row_indices u 0 n
  rw [Nat.zero_add] at row
  rintro ⟨e,le,st,ne,eq⟩
  rw [← row] at eq
  obtain ⟨l,ll,sm,nz,orth⟩ := (BohmanAudit.relation_iff _ 0).mp
    ⟨e,le.trans (len n 0).symm,st,ne,eq⟩
  rw [len] at ll
  obtain ⟨v,v0,hl⟩ := realize l 0 0
  rw [ll] at hl
  rw [← hl] at sm nz orth
  rw [← v0,coords_smooth] at sm
  have hs : Smooth n v := ⟨v0,fun i h => sm i (by omega) (by omega)⟩
  rw [coords_dot,Nat.zero_add] at orth
  have zero := smooth_kernel v hs (by have h : dot 0 v=0 := rfl; omega)
  have allzero (k a : Nat) (h : a+k≤n) : ∀ x∈coords v a k, x=0 := by
    induction k generalizing a with
    | zero => simp [coords]
    | succ k ih =>
      rw [coords,List.forall_mem_cons]
      exact ⟨zero _ (by omega),ih _ (by omega)⟩
  obtain ⟨x,hx,ne⟩ := nz
  exact ne (allzero n 0 (by omega) x hx)

#print axioms smooth_kernel
#print axioms row_free

end BohmanElim
