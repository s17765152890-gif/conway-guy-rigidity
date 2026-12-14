import GapUpperShape
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy DigitTransfer JungPersistence

/-- For the exchange, the offset has multiplicity two at the triangle h.
The endpoint of the path is the negative of the coefficient sum. -/
structure Exchange (h n : Nat) (v : Vec) : Prop where
  pin : v 2=v 3
  start : v 1= -2
  target : dot n v= -50
  step : ∀ i, 1≤i → i<n → UnitStep (v i-v (i+1)+(if i=h then 2 else 0))

theorem Exchange.short {n h k : Nat} {v : Vec} (p : Exchange h n v) (le : k≤n)
    (e : dot k v=dot n v) : Exchange h k v :=
  ⟨p.pin,p.start,by rw [e,p.target],fun i l u => p.step i l (by omega)⟩

theorem Exchange.ordinary {n h k : Nat} {v : Vec} (p : Exchange h n v) (le : k≤n)
    (low : k≤h) : Path k v := by
  refine ⟨⟨by rw [p.start]; decide,by rw [p.start]; decide,-1,by rw [p.start]; decide⟩,p.pin,?_⟩
  intro i hi hi'
  have x := p.step i hi (by omega)
  rwa [if_neg (by omega : i≠h),Int.add_zero] at x

theorem Exchange.up {n h : Nat} {v : Vec} (p : Exchange h n v) (i : Nat) (l : 1≤i)
    (u : i<n) : v i-v (i+1)≤1 := by
  have := (p.step i l u).2; split at this <;> omega

theorem Exchange.regular {n h : Nat} {v : Vec} (p : Exchange h n v) (i : Nat)
    (l : h<i) (u : i<n) : -1≤v i-v (i+1) := by
  have a := (p.step i (by omega) u).1
  rwa [if_neg (by omega : i≠h),Int.add_zero] at a

theorem gap_exchange {m n : Nat} (hm : 1≤m) (kn : JungEntry.K m<n) (b : Int) :
    GapAt m n b ↔ ∃ v, Exchange (JungEntry.K m) n v ∧ v n= -b := by
  have lo := entry_floor hm
  let h := JungEntry.K m
  change h<n at kn
  change 10≤h at lo
  constructor
  · rintro ⟨f,⟨adm,val⟩,bias⟩
    rw [GapRollback.expand,bias,GapRollback.target] at val
    change b*weight n-moment f weight n= -(2*weight h-50) at val
    obtain ⟨q,t,rep,wt,ct⟩ := digitize adm
    obtain ⟨v,a,pin,st,tail,dt⟩ := encode rep n (by omega)
    let y := raise (raise v n (-b)) h (-2)
    have form (i : Nat) (le : i≤n) : y i=v i-b-(if i≤h then 2 else 0) := by
      by_cases x : i≤h <;> simp [y,raise,le,x] <;> omega
    refine ⟨y,⟨?_,?_,?_,?_⟩,?_⟩
    · rw [form 2 (by omega),form 3 (by omega),pin,if_pos (by omega : 2≤h),
        if_pos (by omega : 3≤h)]
    · rw [form 1 (by omega),if_pos (by omega : 1≤h)]; omega
    · unfold y
      rw [raise_dot _ (by omega : h≤n),raise_dot v (Nat.le_refl n),dt,Int.neg_mul]
      unfold retained at wt
      unfold JungPersistence.weight at val wt
      omega
    · intro i li hi
      change UnitStep (y i-y (i+1)+(if i=h then 2 else 0))
      rw [form i (by omega),form (i+1) hi]
      obtain ⟨l,u⟩ := st i li hi
      unfold UnitStep; split <;> split <;> split <;> omega
    · rw [form n (by omega),tail _ (by omega),if_neg (by omega : ¬n≤h)]; omega
  · rintro ⟨v,p,last⟩
    change Exchange h n v at p
    let y := raise v h 2
    have value (i : Nat) : y i=v i+(if i≤h then 2 else 0) := by by_cases z : i≤h <;> simp [y,raise,z]
    have free : Free n y := by
      refine ⟨?_,?_⟩
      · rw [value,value,p.pin,if_pos (by omega : 2≤h),if_pos (by omega : 3≤h)]
      intro i l u
      have eq : y i-y (i+1)=v i-v (i+1)+(if i=h then 2 else 0) := by
        rw [value,value]; split <;> split <;> split <;> omega
      rw [eq]; exact p.step _ l u
    have z := inverse_encode (by omega : 3≤n) free
    rw [value n,if_neg (by omega : ¬n≤h),Int.add_zero,value 1,if_pos (by omega : 1≤h),
      last,p.start,Int.neg_mul] at z
    have dt : dot n y=dot n v+2*weight h := by
      unfold y; rw [raise_dot v (by omega : h≤n)]; rfl
    rw [dt,p.target] at z
    have cnt := CDescent.slot_count (by omega : 3≤n)
    obtain ⟨f,adm,wt,ct⟩ := (digits_iff n (b*weight n+GapRollback.target m) b).mp
      (z.change (by unfold retained GapRollback.target weight h at *; omega) (by omega))
    exact ⟨f,⟨adm,by rw [GapRollback.expand,ct,wt]; omega⟩,ct⟩

/-- Every surviving exact prefix above length seven has already reached
the original collision threshold, irrespective of its final value. -/
theorem Exchange.late {m n : Nat} {v : Vec} (p : Exchange (JungEntry.K m) n v)
    (hm : 1≤m) (hn : 8≤n) : N m≤n := by
  by_cases low : n≤JungEntry.K m
  · exact False.elim (anchor_path n v hn (p.ordinary (by omega) low)
      (Or.inl (Or.inl ⟨p.target,p.start⟩)))
  have hit := (gap_exchange hm (by omega : JungEntry.K m<n) (-v n)).mpr
    ⟨v,p,by omega⟩
  exact hit.late hm (by omega)

#print axioms gap_exchange
#print axioms Exchange.late
end CGGap
