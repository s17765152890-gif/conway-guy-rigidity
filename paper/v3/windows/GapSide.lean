import GapLong
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy JungPersistence

/-- A single insertion has exactly one shifted step, at h, with values
-2, -1, 0. This condition survives restriction to any prefix above h. -/
structure Side (h n : Nat) (v : Vec) : Prop where
  pin : v 2=v 3
  target : Pair (dot n v) (v 1)
  step : ∀ i, 1≤i → i<n → UnitStep (v i-v (i+1)+(if i=h then 1 else 0))

theorem Side.band {n h : Nat} {v : Vec} (p : Side h n v) : Band (v 1) := by
  rcases p.target with ⟨_,z⟩|⟨_,z⟩
  · exact ⟨by omega,by omega,0,by omega⟩
  · exact ⟨by omega,by omega,-1,by omega⟩

theorem Side.start {n h i : Nat} {v : Vec} (p : Side h n v) (hi : i≤h) (le : i≤n) :
    Path i v := by
  refine ⟨p.band,p.pin,?_⟩
  intro j lo jh
  have x := p.step j lo (by omega)
  rwa [if_neg (by omega : j≠h),Int.add_zero] at x

theorem Side.shorten {n h i : Nat} {v : Vec} (p : Side h n v) (le : i≤n)
    (cut : dot i v=dot n v) : Side h i v :=
  ⟨p.pin,by rw [cut]; exact p.target,fun j l u => p.step j l (by omega)⟩

theorem Side.up {n h : Nat} {v : Vec} (p : Side h n v) (i : Nat) (lo : 1≤i) (hi : i<n) :
    v i-v (i+1)≤1 := by
  have x := (p.step _ lo hi).2; split at x <;> omega

theorem Side.wide {n h : Nat} {v : Vec} (p : Side h n v) :
    Wide n h (fun i => -v i) := by
  obtain ⟨l,u,j,w⟩ := p.band
  refine ⟨by simp [p.pin],⟨by omega,by omega,-j,by omega⟩,?_⟩
  intro i lo hi
  obtain ⟨a,b⟩ := p.step _ lo hi
  split <;> split at a <;> split at b <;> omega

/-- Undo the exceptional shift and recover the actual coefficient data. -/
theorem Side.inverse {n h : Nat} {v : Vec} (p : Side h n v) (lo : 10≤h) (hn : h<n) :
    ∃ f, Early.Admissible n f ∧
      Pair (moment f weight n+v n*weight n-weight h) (moment f unitWeight n+v n-1) := by
  let y := raise v h 1
  have value (i : Nat) : y i=v i+(if i≤h then 1 else 0) := by simp [y,raise]
  have free : Free n y := by
    refine ⟨?_,?_⟩
    · rw [value,value,p.pin,if_pos (by omega : 2≤h),if_pos (by omega : 3≤h)]
    intro i l u
    have eq : y i-y (i+1)=v i-v (i+1)+(if i=h then 1 else 0) := by
      rw [value,value]; split <;> split <;> split <;> omega
    rw [eq]; exact p.step _ l u
  have z := inverse_encode (by omega : 3≤n) free
  rw [value n,if_neg (by omega : ¬n≤h),Int.add_zero,value 1,if_pos (by omega : 1≤h)] at z
  have dt : dot n y=dot n v+weight h := by
    unfold y; rw [raise_dot v (by omega : h≤n),Int.one_mul]; rfl
  rw [dt] at z
  have cnt := CDescent.slot_count (by omega : 3≤n)
  obtain ⟨f,adm,wt,ct⟩ := (digits_iff n (dot n v+weight h-v n*weight n) (v 1+1-v n)).mp
    (z.change (by unfold retained weight; omega) (by omega))
  refine ⟨f,adm,?_⟩
  rw [wt,ct,Int.sub_add_cancel,Int.add_sub_cancel,Int.sub_add_cancel,Int.add_sub_cancel]
  exact p.target

/-- Any admissible signed row, with no pivot or tail condition, gives
a difference of actual subset sums. -/
theorem realize_sign {n : Nat} {f : Sign} (hf : Early.Admissible n f)
    (k : Nat) (hk : k≤n) :
    ∃ a∈sums (core n k), ∃ b∈sums (core n k),
      (a:Int)-b=moment f unitWeight k*weight n-moment f weight k := by
  induction k with
  | zero => exact ⟨0,by simp [core,sums],0,by simp [core,sums],by simp [moment]⟩
  | succ k ih =>
    obtain ⟨a,ha,b,hb,eq⟩ := ih (by omega)
    rw [core,moment,moment]
    split
    · next e =>
        have z : f k=0 := by rcases e with rfl|rfl; exact hf.2.1; exact hf.2.2
        exact ⟨a,ha,b,hb,by simpa [z] using eq⟩
    · have rng := hf.1 k hk
      have := cgU_mono (by omega : k≤n)
      have cast : ((cgU n-cgU k : Nat):Int)=weight n-weight k := by unfold weight; omega
      by_cases z : f k=0
      · exact ⟨a,Lower.keep ha,b,Lower.keep hb,by simpa [z] using eq⟩
      by_cases e : f k=1
      · refine ⟨_,Lower.takeElem ha,b,Lower.keep hb,?_⟩
        simp only [e,unitWeight,Int.one_mul,Int.add_mul,Int.natCast_add,cast]
        omega
      · have neg : f k= -1 := by omega
        refine ⟨a,Lower.keep ha,_,Lower.takeElem hb,?_⟩
        simp only [neg,unitWeight,Int.neg_one_mul,Int.add_mul,Int.natCast_add,cast]
        omega

theorem side_early {m n : Nat} {v : Vec} (hm : 1≤m) (hn : JungEntry.K m<n)
    (end_ : n<N m) (s : Side (JungEntry.K m) n v) : False := by
  have low := entry_floor hm
  have u := cgU_mono low
  have kn := cgU_mono (by omega : JungEntry.K m≤n)
  have e : cgU 10=309 := by decide
  have nd := (distinct_iff hm n).mpr ⟨by omega,end_⟩
  obtain ⟨f,adm,pair⟩ := s.inverse low hn
  obtain ⟨a,ha,b,hb,eq⟩ := realize_sign adm n (Nat.le_refl _)
  rcases pair with ⟨w,z⟩|⟨w,z⟩
  · have add : moment f unitWeight n*weight n+v n*weight n=weight n := by
      rw [←Int.add_mul,show moment f unitWeight n+v n=1 by omega,Int.one_mul]
    have sub : (sums ((cgU n-JungEntry.delta m)::core n n)).Nodup :=
      (List.pairwise_append.mp nd).1
    apply Lower.separated sub ha hb
    unfold weight at w eq add
    unfold JungEntry.delta; omega
  · have add : moment f unitWeight n*weight n+v n*weight n= -weight n := by
      rw [←Int.add_mul,show moment f unitWeight n+v n= -1 by omega,Int.neg_one_mul]
    unfold replacement at nd
    apply Lower.separated nd (Lower.keep hb) (Lower.keep ha)
    unfold weight at w eq add
    unfold JungEntry.y JungEntry.delta; omega

#print axioms Side.wide
#print axioms Side.inverse
#print axioms realize_sign
#print axioms side_early
end CGGap
