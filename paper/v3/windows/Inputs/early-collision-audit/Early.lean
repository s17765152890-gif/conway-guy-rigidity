import Persistence
import Theorem1
namespace Early
open ConwayGuy JungEntry JungPersistence BohmanAudit

def E (m : Nat) := K m + 3
def EarlyCollision (m : Nat) := ∃ n, E m ≤ n ∧ n < N m ∧ ¬(sums (replacement m n)).Nodup

def R (n i : Nat) : Int := (cgU n : Int) - cgU i
def val (n : Nat) (f : Sign) : Nat → Int
| 0 => 0
| j+1 => val n f j + f j * R n j

def Small (n : Nat) (f : Sign) := ∀ i, i<n → -1≤f i ∧ f i≤1
def Admissible (n : Nat) (f : Sign) := Small n f ∧ f 0=0 ∧ f 2=0

theorem free {n : Nat} {f : Sign} (small : Small n f) (nz : f 0≠0 ∨ f 2≠0)
    (hn : 3≤n) : val n f n ≠ 0 := by
  have build (j : Nat) (hj : j≤n) :
      ∃ e : List Int, e.length=(cgTailAux n j).length ∧ (∀ x∈e,step x) ∧
      (∀ i, i<j → f i∈e) ∧ dot e ((cgTailAux n j).map Int.ofNat)=val n f j := by
    induction j with
    | zero => exact ⟨[],rfl,by simp,by simp,rfl⟩
    | succ j ih =>
      obtain ⟨e,len,st,mem,eq⟩ := ih (by omega)
      refine ⟨f j::e,by simp [cgTailAux,len],List.forall_mem_cons.mpr ⟨?_,st⟩,?_,?_⟩
      · have := small j hj
        unfold step; omega
      · intro i hi
        by_cases a : i=j
        · simp [a]
        · exact List.mem_cons_of_mem _ (mem i (by omega))
      · have cast : Int.ofNat (cgU n-cgU j)=R n j := by
          have := cgU_mono (show j≤n by omega)
          change ((cgU n-cgU j : Nat) : Int) = _
          unfold R; omega
        simp only [cgTailAux,List.map_cons,dot,eq,cast,val,Int.add_comm]
  obtain ⟨e,len,st,mem,eq⟩ := build n (by omega)
  intro h
  apply full_free n
  refine ⟨e,len,st,?_,eq.trans h⟩
  rcases nz with h0|h2
  · exact ⟨_,mem 0 (by omega),h0⟩
  · exact ⟨_,mem 2 (by omega),h2⟩

def changeAt (f : Sign) (i : Nat) (a : Int) : Sign :=
  fun j => if j=i then f j+a else f j

theorem update (n : Nat) (f : Sign) (i : Nat) (a : Int) (j : Nat) :
    val n (changeAt f i a) j=val n f j + (if i<j then a*R n i else 0) := by
  induction j with
  | zero => simp [val]
  | succ j ih =>
    rw [val,ih,val]
    by_cases h : j=i
    · subst j; simp [changeAt,Int.add_mul]; omega
    · simp only [changeAt,if_neg h,show (i<j+1)=(i<j) by apply propext; omega]
      omega

theorem obstruction {n k : Nat} (hk : 6<k) (hn : k<n) {f : Sign}
    (hf : Admissible n f) (a b c : Int) (ha : -1≤a ∧ a≤1) (hb : b=0 ∨ b=1)
    (nz : a≠0 ∨ b≠0)
    (eq : val n f n = a*R n 0 + b*R n 2 + c*R n 6 - c*R n k) :
    ¬(-1≤f 6-c ∧ f 6-c≤1 ∧ -1≤f k+c ∧ f k+c≤1) := by
  intro good
  let u := changeAt (changeAt (changeAt (changeAt f 0 (-a)) 2 (-b)) 6 (-c)) k c
  obtain ⟨sm,z,t⟩ := hf
  have su : Small n u := by
    intro i hi
    have := sm i hi
    by_cases e : i=k
    · subst i; simp [u,changeAt,show k≠6 by omega,show k≠2 by omega,show k≠0 by omega]; omega
    by_cases h : i=6
    · subst i; simp [u,changeAt,e]; omega
    by_cases j : i=2
    · subst i; simp [u,changeAt,e,t]; omega
    by_cases l : i=0
    · subst i; simp [u,changeAt,e,z]; omega
    simpa [u,changeAt,e,h,j,l] using this
  have nu : u 0≠0 ∨ u 2≠0 := by
    simp [u,changeAt,show 0≠k by omega,show 2≠k by omega,z,t]
    omega
  apply free su nu (by omega)
  unfold u
  rw [update,update,update,update]
  simp only [if_pos hn,if_pos (show 6<n by omega),if_pos (show 2<n by omega),
    if_pos (show 0<n by omega),Int.neg_mul]
  omega

theorem sign_restrictions {m n : Nat} (hm : 6≤m) (he : E m≤n)
    {f : Sign} (hf : Admissible n f) :
    (val n f n = (↑(cgU n-delta m) : Int) → f 6=1 ∨ f (K m)= -1) ∧
    (val n f n = (y n m : Int) → f 6= -1 ∨ f (K m)=1) ∧
    (val n f n = (y n m : Int)-(↑(cgU n-delta m) : Int) →
      ¬(f 6=1 ∧ f (K m)= -1)) := by
  have hk : 6<K m := by
    have h := Nat.mul_le_mul (show 9≤m+3 by omega) (show 10≤m+4 by omega)
    unfold K; omega
  unfold E at he
  have hn : K m<n := by omega
  have u := cgU_mono (Nat.le_of_lt hn)
  have lo := cgU_mono (Nat.le_of_lt hk)
  have six : cgU 6=24 := by decide
  have two : cgU 2=2 := by decide
  have zero : cgU 0=0 := by decide
  have s := hf.1 6 (by omega)
  have r := hf.1 (K m) hn
  unfold y delta
  refine ⟨?_,?_,?_⟩
  · intro eq
    have h := obstruction hk hn hf 1 0 (-1) (by decide) (by decide) (by decide)
      (by unfold R; simp only [Int.one_mul,Int.zero_mul,Int.neg_mul]; omega)
    omega
  · intro eq
    have h := obstruction hk hn hf 0 1 1 (by decide) (by decide) (by decide)
      (by unfold R; simp only [Int.one_mul,Int.zero_mul]; omega)
    omega
  · intro eq
    have h := obstruction hk hn hf (-1) 1 2 (by decide) (by decide) (by decide)
      (by unfold R; simp only [Int.one_mul,Int.neg_mul]; omega)
    omega

#print axioms sign_restrictions
theorem lift {n j : Nat} (hj : j≤n) {t : Int} (d : Diff (core n j) t) :
    ∃ f, Admissible n f ∧ val n f j=t ∧ ∀ i, j≤i → f i=0 := by
  induction j generalizing t with
  | zero =>
    simp [Diff,core,sums] at d
    exact ⟨fun _ => 0,⟨by intro i hi; simp,rfl,rfl⟩,by simp [val]; omega,by simp⟩
  | succ j ih =>
    rw [core] at d
    split at d
    · obtain ⟨f,h,v,z⟩ := ih (by omega) d
      exact ⟨f,h,by simp [val,z j (by omega),v],fun i e => z i (by omega)⟩
    next ne =>
      have le := cgU_mono (show j≤n by omega)
      have ex : ∃ a : Int, -1≤a ∧ a≤1 ∧ Diff (core n j) (t-a*R n j) := by
        rcases (diff_cons _ _ _).mp d with h|h|h
        · exact ⟨0,by decide,by decide,by simpa using h⟩
        · refine ⟨1,by decide,by decide,?_⟩
          rw [show t-1*R n j=t-↑(cgU n-cgU j) by unfold R; simp; omega]
          exact h
        · refine ⟨-1,by decide,by decide,?_⟩
          rw [show t-(-1)*R n j=t+↑(cgU n-cgU j) by unfold R; simp; omega]
          exact h
      obtain ⟨a,l,r,e⟩ := ex
      obtain ⟨f,⟨sm,z0,z2⟩,v,z⟩ := ih (by omega) e
      refine ⟨changeAt f j a,⟨?_,?_,?_⟩,?_,?_⟩
      · intro i hi
        by_cases h : i=j
        · subst i; simp [changeAt,z j (by omega)]; omega
        · simpa [changeAt,h] using sm i hi
      · simp [changeAt,show 0≠j by omega,z0]
      · simp [changeAt,show 2≠j by omega,z2]
      · rw [update,val,z j (by omega),v]; simp
      · intro i hi; simp [changeAt,show i≠j by omega,z i (by omega)]

theorem original (n : Nat) (hn : 3≤n) :
    (sums ((cgU n-2)::cgU n::core n n)).Nodup := by
  have aux (j : Nat) (h : 3≤j) :
      (cgTailAux n j).Perm ((cgU n-2)::cgU n::core n j) := by
    induction h with
    | refl =>
      have e : cgU 2=2 := by decide
      simp [cgTailAux,core,e,cgU_zero]
      exact List.Perm.swap _ _ _
    | @step j h ih =>
      rw [cgTailAux,core]
      split
      · next e =>
          have jj : 3≤j := h
          omega
      exact (ih.cons _).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _))
  exact (Lower.sums_perm (aux n hn)).nodup_iff.mp (theorem1 n)

theorem early_witness {m n : Nat} (hm : 6≤m) (he : E m≤n)
    (bad : ¬(sums (replacement m n)).Nodup) :
    ∃ f, Admissible n f ∧
      ((val n f n=↑(cgU n-delta m) ∧ (f 6=1 ∨ f (K m)= -1)) ∨
       (val n f n=↑(y n m) ∧ (f 6= -1 ∨ f (K m)=1)) ∨
       (val n f n=↑(y n m)-(↑(cgU n-delta m) : Int) ∧ ¬(f 6=1 ∧ f (K m)= -1))) := by
  unfold E at he
  have hn : 3≤n := by omega
  have uk := cgU_mono (show K m≤n by omega)
  have k0 := Nat.mul_le_mul (show 9≤m+3 by omega) (show 10≤m+4 by omega)
  have kl : 7≤K m := by unfold K; omega
  have ku := cgU_mono kl
  have h7 : cgU 7=44 := by decide
  let x := cgU n-delta m
  have lt : x<y n m := by unfold x y delta; omega
  have total : x+y n m=cgU n+(cgU n-2) := by unfold x y delta; omega
  have test := FixedTotal.three_tests (original n hn) total (Nat.ne_of_lt lt)
  have get (d : Nat) (hd : FixedTotal.InD (core n n) d) :
      ∃ f, Admissible n f ∧ val n f n=↑d := by
    obtain ⟨u,hu,v,hv,e⟩ := hd
    obtain ⟨f,h,g,_⟩ := lift (Nat.le_refl n) (t:=(d:Int)) ⟨u,hu,v,hv,by omega⟩
    exact ⟨f,h,g⟩
  by_cases ax : FixedTotal.InD (core n n) x
  · obtain ⟨f,h,e⟩ := get _ ax
    exact ⟨f,h,Or.inl ⟨e,(sign_restrictions hm he h).1 e⟩⟩
  by_cases ay : FixedTotal.InD (core n n) (y n m)
  · obtain ⟨f,h,e⟩ := get _ ay
    exact ⟨f,h,Or.inr (Or.inl ⟨e,(sign_restrictions hm he h).2.1 e⟩)⟩
  have ag : FixedTotal.InD (core n n) ((x-y n m)+(y n m-x)) :=
    Classical.byContradiction fun no => bad (test.mpr ⟨ax,ay,no⟩)
  obtain ⟨f,h,e⟩ := get _ ag
  have eq : val n f n=↑(y n m)-(x:Int) := by omega
  exact ⟨f,h,Or.inr (Or.inr ⟨eq,(sign_restrictions hm he h).2.2 eq⟩)⟩

#print axioms early_witness
end Early
