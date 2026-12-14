import Entry
import FixedTotal

/- Henry Chan Jung, Two Changes to Conway–Guy Sets Below Shen’s Bound, §3.
The coefficient convention is +1 on B and -1 on A. -/
namespace JungPersistence
open ConwayGuy JungEntry

def p (n : Nat) := cgP (n+1)
abbrev Sign := Nat → Int

def moment (f : Sign) (u : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => moment f u n + f n * u n

def weight (i : Nat) : Int := cgU i
def unitWeight (_ : Nat) : Int := 1

structure Witness (n : Nat) (gap : Int) (f : Sign) : Prop where
  size : 7≤n
  range : ∀ i, i<n → -1≤f i ∧ f i≤1
  omit0 : f 0=0
  omit2 : f 2=0
  bias : moment f unitWeight n=1
  value : moment f weight n-weight n=gap
  pivot : f (p n) = if p n=cgP n then 0 else 1
  tail : ∀ i, p n<i → i<n → f i=1

theorem pointer {n : Nat} (hn : 7≤n) :
    3≤p n ∧ p n<n ∧ (p (n+1)=p n ∨ p (n+1)=p n+1) ∧
    (p n=cgP n → p (n+1)=p n+1) := by
  have h := cgP_mono (by decide : 2≤7) hn
  have a : cgP 7=3 := by decide
  have b := cgP_mono_succ (by omega : 2≤n)
  have c := cgP_mono_succ (by omega : 2≤n+1)
  have d := back (by omega : 3≤n+1)
  have r := cgR_mono (by omega : 2≤n+1) (show n+1≤n+1+1 by omega)
  have r0 := cgR_le (by omega : 2≤n)
  have r1 := cgR_le (by omega : 2≤n+1)
  have r2 := cgR_le (by omega : 2≤n+1+1)
  have g := cgR_ge_two (by omega : 2≤n)
  have no : cgR (n+1+1)<cgR n+2 := by
    have lo : n<triStart (cgR n+1) := by
      have := cgR_ge_iff (by omega : 2≤n) (show 2≤cgR n+1 by omega)
      omega
    have eq := triStart_succ (cgR n+1) (by omega)
    have := cgR_ge_iff (by omega : 2≤n+1+1) (show 2≤cgR n+1+1 by omega)
    change cgR (n+1+1)<cgR n+1+1
    omega
  unfold p
  simp only [cgP] at *
  omega

def advance (n : Nat) (f : Sign) (i : Nat) :=
  if i=n then (1:Int) else if i=p n then f i-1 else f i

theorem update_moment {n : Nat} (hn : 7≤n) (f u : Sign) :
    moment (advance n f) u (n+1)=moment f u n-u (p n)+u n := by
  have aux (k : Nat) (hk : k≤n) :
      moment (advance n f) u k=moment f u k - if p n<k then u (p n) else 0 := by
    induction k with
    | zero => simp [moment]
    | succ k ih =>
      rw [moment,moment,ih (by omega)]
      by_cases e : k=p n
      · subst k
        simp [advance,show p n≠n by omega,Int.sub_mul]
        omega
      · have iff : p n<k+1 ↔ p n<k := by omega
        simp [advance,show k≠n by omega,e,iff]
        omega
  rw [moment,aux n (Nat.le_refl _),if_pos (pointer hn).2.1]
  simp [advance]

theorem propagate {n : Nat} {gap : Int} {f : Sign} (h : Witness n gap f) :
    Witness (n+1) gap (advance n f) := by
  have hn := h.size
  obtain ⟨low,lt,steps,after⟩ := pointer hn
  refine ⟨by omega,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    by_cases e : i=n
    · simp [advance,e]
    by_cases a : i=p n
    · subst i
      simp only [advance,if_neg e,if_true,h.pivot]
      split <;> decide
    · simpa [advance,e,a] using h.range i (by omega)
  · simp [advance,show 0≠n by omega,show 0≠p n by omega,h.omit0]
  · simp [advance,show 2≠n by omega,show 2≠p n by omega,h.omit2]
  · rw [update_moment hn,h.bias]; rfl
  · rw [update_moment hn,← h.value]
    have recu := cgU_rec_add (by omega : 2≤n+1)
    rw [Nat.add_sub_cancel] at recu
    unfold weight p
    omega
  · change advance n f (p (n+1))=if p (n+1)=p n then 0 else 1
    rcases steps with e|e
    · have ne : p n≠cgP n := by omega
      simp [advance,e,show p n≠n by omega,h.pivot,ne]
    · rw [e]
      by_cases eq : p n+1=n
      · simp [advance,eq,show n≠p n by omega]
      · simp [advance,eq,h.tail (p n+1) (by omega) (by omega)]
  · intro i hi he
    by_cases e : i=n
    · simp [advance,e]
    · simp [advance,e,show i≠p n by omega,h.tail i (by omega) (by omega)]


def core (n : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => if k=0 ∨ k=2 then core n k else (cgU n-cgU k)::core n k

open Lower

theorem realize {n : Nat} {gap : Int} {f : Sign} (h : Witness n gap f)
    (k : Nat) (hk : k≤n) :
    ∃ a∈sums (core n k), ∃ b∈sums (core n k),
      (a:Int)-b=moment f weight k - moment f unitWeight k * weight n := by
  induction k with
  | zero => exact ⟨0,by simp [core,sums],0,by simp [core,sums],by simp [moment]⟩
  | succ k ih =>
    obtain ⟨a,ha,b,hb,eq⟩ := ih (by omega)
    rw [core,moment,moment]
    split
    · next e =>
        have z : f k=0 := by rcases e with rfl|rfl; exact h.omit0; exact h.omit2
        exact ⟨a,ha,b,hb,by simpa [z] using eq⟩
    · have rng := h.range k hk
      have := cgU_mono (by omega : k≤n)
      have cast : ((cgU n-cgU k : Nat):Int)=weight n-weight k := by unfold weight; omega
      by_cases z : f k=0
      · exact ⟨a,keep ha,b,keep hb,by simpa [z] using eq⟩
      by_cases e : f k=1
      · refine ⟨a,keep ha,_,takeElem hb,?_⟩
        simp only [e,unitWeight,Int.one_mul,Int.add_mul,Int.natCast_add,cast]
        omega
      · have neg : f k= -1 := by omega
        refine ⟨_,takeElem ha,b,keep hb,?_⟩
        simp only [neg,unitWeight,Int.neg_one_mul,Int.add_mul,Int.natCast_add,cast]
        omega

theorem collision {n x y : Nat} {f : Sign} (h : Witness n ((y:Int)-x) f) :
    ¬(sums (y::x::core n n)).Nodup := by
  obtain ⟨a,ha,b,hb,e⟩ := realize h n (Nat.le_refl _)
  rw [h.bias,Int.one_mul,h.value] at e
  intro nd
  exact separated nd (takeElem ha) (keep hb) (by omega)

def iterate (a : Nat) (f : Sign) : Nat → Sign
  | 0 => f
  | k+1 => advance (a+k) (iterate a f k)

theorem persists {a : Nat} {gap : Int} {f : Sign} (h : Witness a gap f)
    (k : Nat) : Witness (a+k) gap (iterate a f k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact propagate ih

def initial (i : Nat) : Int :=
  if i∈[1,4,6,7,8,10,11,12] then -1 else
  if i∈[5,9,13] ∨ 14≤i then 1 else 0

set_option maxRecDepth 10000
theorem start20 : Witness 20 568 initial := by
  refine ⟨by decide,?_,by decide,by decide,by decide,by decide,by decide,?_⟩
  · intro i _
    unfold initial
    (repeat' split) <;> decide
  · intro i l hi
    rw [show p 20=14 by decide] at l
    simp [initial,show 14≤i by omega]
    omega

#print axioms propagate
#print axioms collision
#print axioms persists
#print axioms start20


/-- Transport a witness to any later dimension. -/
theorem high {a : Nat} {gap : Int} {f : Sign} (h : Witness a gap f)
    {n : Nat} (ha : a≤n) : ∃ u, Witness n gap u := by
  have r := persists h (n-a)
  rw [Nat.add_sub_of_le ha] at r
  exact ⟨_,r⟩

def N (m : Nat) := if m=1 then 20 else K (m+1)+4

theorem ptr4 (m : Nat) :
    let k := K (m+1)
    cgP (k+4)=K m+2 ∧ cgP (k+5)=K m+3 := by
  let k := K (m+1)
  have hk : k=K m+(m+4) := next m
  have v : triStart (m+6)=k+2 := triangular (m+1)
  have z := triStart_succ (m+6) (by omega)
  have r (j : Nat) (l : k+2≤j) (u : j≤k+5) : cgR j=m+6 := by
    have := cgR_ge_iff (by omega : 2≤j) (show 2≤m+6 by omega)
    have := cgR_ge_iff (by omega : 2≤j) (show 2≤m+6+1 by omega)
    omega
  change cgP (k+4)=_ ∧ cgP (k+5)=_
  unfold cgP
  rw [r (k+4) (by omega) (by omega),r (k+5) (by omega) (by omega)]
  omega

/-- Move one unit of signed weight from j to j+1, leaving the bias fixed. -/
def move (f : Sign) (j i : Nat) : Int :=
  if i=j then -1 else if i=j+1 then 1 else f i

theorem moved {f : Sign} {j n : Nat} (a : f j=0) (b : f (j+1)=0)
    (h : j+1<n) (u : Sign) :
    moment (move f j) u n=moment f u n-u j+u (j+1) := by
  have same (k : Nat) (hk : k≤j) : moment (move f j) u k=moment f u k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [moment,moment,ih (by omega)]
      simp [move,show k≠j by omega,show k≠j+1 by omega]
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases e : k=j+1
    · subst k
      simp only [moment,same j (Nat.le_refl _),a,b]
      simp [move]; omega
    · rw [moment,moment,ih (by omega)]
      simp [move,show k≠j by omega,e]; omega

theorem shift {n j : Nat} {gap : Int} {f : Sign} (h : Witness n gap f)
    (lo : 2<j) (hi : j+1<p n) (a : f j=0) (b : f (j+1)=0) :
    Witness n (gap-weight j+weight (j+1)) (move f j) := by
  have lt := (pointer h.size).2.1
  refine ⟨h.size,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i l
    unfold move
    split
    · decide
    split
    · decide
    exact h.range i l
  · simp [move,show 0≠j by omega,h.omit0]
  · simp [move,show 2≠j by omega,show 2≠j+1 by omega,h.omit2]
  · rw [moved a b (by omega),h.bias]; rfl
  · rw [moved a b (by omega),← h.value]; omega
  · simp [move,show p n≠j by omega,show p n≠j+1 by omega,h.pivot]
  · intro i l u
    simp [move,show i≠j by omega,show i≠j+1 by omega,h.tail i l u]


/-- At K(m+2)+2 the next two ordinary pivots empty consecutive slots.
Filling those slots with -1,+1 changes the gap to the next offset. -/
theorem next_witness (m : Nat) (hm : 1≤m) {f : Sign}
    (h : Witness (N m) (2*weight (K m)-50) f) :
    ∃ u, Witness (N (m+1)) (2*weight (K (m+1))-50) u := by
  let k := K (m+1)
  let r := K (m+1+1)
  have hr : r=k+(m+1+4) := next (m+1)
  have hk : 6≤k := base (m+1)
  have earlier : N m≤r+2 := by
    unfold N
    change (if m=1 then 20 else k+4)≤r+2
    split
    · next e => subst m; decide
    · omega
  obtain ⟨g,hg⟩ := high h earlier
  have ptr : cgP (r+2)=k ∧ cgP (r+3)=k+1 :=
    (pointers (m+1)).2
  have ptr' : cgP (r+4)=k+2 ∧ cgP (r+5)=k+3 := ptr4 (m+1)
  have q : p (r+2)=k+1 := ptr.2
  have q' : p (r+3)=k+2 := ptr'.1
  have q'' : p (r+4)=k+3 := ptr'.2
  have h1 : Witness (r+3) _ _ := propagate hg
  have h2 : Witness (r+4) _ _ := propagate h1
  have first := hg.pivot
  rw [q,ptr.1,if_neg (by omega)] at first
  have second := h1.pivot
  rw [q',ptr.2,if_neg (by omega)] at second
  have a : advance (r+3) (advance (r+2) g) (k+1)=0 := by
    simp [advance,q,q',show k+1≠r+3 by omega,show k+1≠r+2 by omega,first]
  have b : advance (r+3) (advance (r+2) g) (k+2)=0 := by
    rw [advance,if_neg (by omega),q',if_pos rfl,second]; rfl
  have result := shift h2 (j:=k+1) (by omega) (by omega) a b
  have shiftGap : 2*weight (K m)-50-weight (k+1)+weight (k+1+1)=2*weight k-50 := by
    have e1 := cgU_rec_add (by omega : 2≤k+1)
    have e2 := cgU_rec_add (by omega : 2≤k+2)
    have p1 : cgP (k+1)=K m := (pointers m).1
    have p2 : cgP (k+2)=K m := (pointers m).2.1
    rw [p1,Nat.add_sub_cancel] at e1
    rw [p2,show k+2-1=k+1 by omega] at e2
    unfold weight
    rw [show k+1+1=k+2 by omega]
    omega
  rw [shiftGap] at result
  rw [N,if_neg (by omega : m+1≠1)]
  exact ⟨_,result⟩


theorem all_starts (m : Nat) (hm : 1≤m) :
    ∃ f, Witness (N m) (2*weight (K m)-50) f := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : m=0
    · subst m
      rw [show N (0+1)=20 by decide,show 2*weight (K (0+1))-50=568 by decide]
      exact ⟨_,start20⟩
    obtain ⟨f,hf⟩ := ih (by omega)
    exact next_witness m (by omega) hf

def replacement (m n : Nat) := y n m :: (cgU n-delta m) :: core n n

/-- Jung, Theorem 1 (collision part). No assertion of earliest failure. -/
theorem persistent_collision {m n : Nat} (hm : 1≤m) (hn : N m≤n) :
    ¬(sums (replacement m n)).Nodup := by
  obtain ⟨f,hf⟩ := all_starts m hm
  obtain ⟨u,hu⟩ := high hf hn
  have kn : K m≤n := by
    unfold N at hn
    split at hn
    · next e =>
        subst m
        have : K 1=10 := by decide
        omega
    · rw [JungEntry.next] at hn; omega
  have lower := cgU_mono (base m)
  have upper := cgU_mono kn
  have six : cgU 6=24 := by decide
  have eq : (y n m : Int) - (↑(cgU n-delta m) : Int) = 2*weight (K m)-50 := by
    unfold y delta weight
    omega
  unfold replacement
  apply collision (f:=u)
  rwa [eq]

#print axioms next_witness
#print axioms all_starts
#print axioms persistent_collision

end JungPersistence
