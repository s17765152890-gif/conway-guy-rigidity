import GapStairBase
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy JungPersistence

/-- Each descent yields a nonpositive endpoint. Only the bottom row
T(5)..T(6) has to be checked directly. -/
theorem stair_exclusion {r m : Nat} {v : Vec} (hr : 6≤r) (s : Stair (K r) m v)
    (sg : g m≤K r+1) (km : K r≤m) (goal : Root (dot m v) (v 1)) : False := by
  induction hr generalizing m v with
  | refl =>
    obtain ⟨y,yst,u,t⟩ := s.shrink (by decide : 6≤6) sg km goal
    exact stair_bottom yst u t
  | @step r hr ih =>
    change 6≤r at hr
    obtain ⟨y,yst,_,t⟩ := s.shrink (by omega : 6≤r+1) sg km goal
    have a := tri_step r
    have b := (boundaries hr).2.1
    change Stair (K r) (L r) y at yst
    change Root (dot (L r) y) (y 1) at t
    exact ih yst (by omega) (by unfold K L; omega) t

/-- A raw triangle has only one exceptional step. At the rightmost
dimension its sign has to point up. -/
theorem single_exception {r n : Nat} {v : Vec} (hr : 6≤r) (s : Stair (K r) n v)
    (kn : K r<n) (end_ : n≤L r+3)
    (regular : ∀ j, K r<j → j<n → -1≤v j-v (j+1))
    (last : v n=0 ∨ 0<v n) (goal : Root (dot n v) (v 1)) : False := by
  obtain ⟨h,_,_,_,_⟩ := boundaries hr
  have ⟨_,k,l⟩ := sizes (by omega : 5≤r)
  have g2 : g (L r+2)=K r+1 := g_block r 0 (by omega)
  have g3 : g (L r+3)=K r+2 := by
    exact g_block r 1 (by omega)
  rcases last with z|p
  · have e := dot_step v (n-1)
    rw [show n-1+1=n by omega,z,Int.zero_mul,Int.add_zero] at e
    have := mono (by omega : n-1≤L r+2)
    exact stair_exclusion hr (s.short (by omega : n-1≤n)) (by omega) (by omega) (by rwa [e] at goal)
  · by_cases x : n≤L r+2
    · have := mono x
      exact stair_exclusion hr s (by omega) (by omega) goal
    have z : g n=K r+2 := by rwa [show n=L r+3 by omega]
    obtain ⟨b,bk,lt,gb,exc,_⟩ := s.interrupt (by omega) (by omega) goal (by omega) p
    have := regular b (by omega) lt
    omega

/-- Write the target G as 2u[K]−50 and append the terminal height -b. -/
theorem gap_nonpositive {m n : Nat} {b : Int} (hm : 3≤m)
    (kn : JungEntry.K m<n) (up : n<N m) (hb : b=0 ∨ b= -1) (hit : GapAt m n b) :
    False := by
  let r := m+3
  have hr : 6≤r := by unfold r; omega
  rw [index_k] at kn
  rw [index_n hm] at up
  change K r<n at kn
  change n<L r+4 at up
  obtain ⟨h,_,_,_,_⟩ := boundaries hr
  obtain ⟨_,k,l⟩ := sizes (by omega : 5≤r)
  obtain ⟨f,⟨adm,val⟩,bias⟩ := hit
  rw [GapRollback.expand,bias,GapRollback.target,index_k] at val
  change b*weight n-moment f weight n= -(2*weight (K r)-50) at val
  obtain ⟨q,t,rep,wt,ct⟩ := digitize adm
  obtain ⟨v,a,pin,st,tail,dt⟩ := encode rep n (by omega)
  let y := raise (raise v n (-b)) (K r) (-2)
  have form (i : Nat) (le : i≤n) : y i=v i-b-(if i≤K r then 2 else 0) := by
    by_cases x : i≤K r <;> simp [y,raise,le,x] <;> omega
  have first : y 1= -2 := by
    rw [form 1 (by omega),if_pos (by omega : 1≤K r)]
    omega
  have diff (i : Nat) (hi : i<n) :
      y i-y (i+1)=v i-v (i+1)-(if i=K r then 2 else 0) := by
    rw [form i (by omega),form (i+1) hi]
    split <;> split <;> split <;> omega
  have low : Path (K r) y := by
    refine ⟨⟨by omega,by omega,-1,by omega⟩,?_,?_⟩
    · rw [form 2 (by omega),form 3 (by omega),pin,if_pos (by omega : 2≤K r),
        if_pos (by omega : 3≤K r)]
    · intro i lo hi
      rw [diff i (by omega),if_neg (by omega : i≠K r),Int.sub_zero]
      exact st i lo (by omega)
  have reg (i : Nat) (lo : K r<i) (hi : i<n) : -1≤y i-y (i+1) := by
    rw [diff i hi,if_neg (by omega : i≠K r),Int.sub_zero]; exact (st i (by omega) hi).1
  have stair : Stair (K r) n y := by
    refine ⟨low,?_,?_,?_,?_⟩
    · intro i lo hi; have := (st i lo hi).2; rw [diff _ hi]; split <;> omega
    · intro i lo hi; have := (st i (by omega) hi).1; rw [diff _ hi]; split <;> omega
    · intro i lo hi; have := reg i lo hi; omega
    · intro j lo hi ex; have := reg j lo hi; omega
  apply single_exception hr stair kn (by omega) reg
  · rw [form n (by omega),tail _ (by omega),if_neg (by omega : ¬n≤K r)]; omega
  · left; refine ⟨?_,first⟩
    unfold y
    rw [raise_dot _ (by omega : K r≤n),raise_dot v (Nat.le_refl n),dt,Int.neg_mul]
    unfold retained at wt
    unfold JungPersistence.weight at val wt
    omega

#print axioms stair_exclusion
#print axioms single_exception
#print axioms gap_nonpositive
end CGGap
