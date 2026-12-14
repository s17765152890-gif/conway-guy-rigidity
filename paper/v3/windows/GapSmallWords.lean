import GapForkBridge
namespace CGGap
open BohmanWindow ConwayGuy DigitTransfer JungPersistence

/-- Signed rows written in decreasing index order, including zeros at
the two omitted indices. -/
def word (f : Sign) : Nat → List Int
  | 0 => []
  | i+1 => f i::word f i

theorem word_eq {f g : Sign} {n : Nat} : word f n=word g n ↔ ∀ i, i<n → f i=g i := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [word,word,List.cons.injEq,ih]
    constructor
    · rintro ⟨e,t⟩ i l
      by_cases u : i=n
      · rwa [u]
      exact t _ (by omega)
    exact fun h => ⟨h _ (by omega),fun i l => h i (by omega)⟩

/-- A short kernel computation used only for the seeds and the first
five-slot transition. Both weight and count are retained at each step. -/
def tinyWords : Nat → Int → Int → List (List Int)
  | 0, q, t => if q=0 ∧ t=0 then [[]] else []
  | i+1, q, t =>
    if q<0 ∨ t<0 ∨ 2*retained (i+1)<q ∨ 2*(slots (i+1):Int)<t then []
    else if i=0 ∨ i=2 then (tinyWords i q t).map (0::·)
    else (tinyWords i q t).map (1::·) ++
         (tinyWords i (q-weight i) (t-1)).map (0::·) ++
         (tinyWords i (q-2*weight i) (t-2)).map ((-1)::·)

theorem wc_bounds {n : Nat} {f : Sign} (a : Early.Admissible n f) :
    0≤dc f n ∧ dc f n≤2*(slots n:Int) := by
  obtain ⟨_,_,_,_,c⟩ := digits_of a
  obtain ⟨_,_,_,_,c'⟩ := digitize a
  unfold dc at *; omega

theorem tiny_complete {n : Nat} {f : Sign} (a : Early.Admissible n f) :
    word f n ∈ tinyWords n (dw f n) (dc f n) := by
  induction n with
  | zero => exact List.mem_cons_self
  | succ n ih =>
    have prev := ih (adm_cut a (by omega))
    have x := dw_bounds a
    have y := wc_bounds a
    rw [word,tinyWords,if_neg (by omega)]
    by_cases skip : n=0 ∨ n=2
    · have e : f n=0 := by rcases skip with rfl|rfl; exact a.2.1; exact a.2.2
      have w : dw f (n+1)=dw f n ∧ dc f (n+1)=dc f n := by
        simp [dw,dc,retained,mass,slots,skip,moment,e]
      rw [if_pos skip,w.1,w.2,e]
      exact List.mem_map.mpr ⟨_,prev,rfl⟩
    have v : dw f (n+1)=dw f n+(1-f n)*weight n ∧ dc f (n+1)=dc f n+1-f n := by
      unfold dw dc retained
      rw [mass,slots,if_neg skip,moment,moment,unitWeight,Int.mul_one,Int.sub_mul,Int.one_mul,
        if_neg skip]
      unfold weight; omega
    rw [if_neg skip,List.mem_append,List.mem_append]
    have rng := a.1 n (by omega)
    rcases (show f n=1 ∨ f n=0 ∨ f n= -1 by omega) with s|s|s
    · rw [s,Int.sub_self,Int.zero_mul] at v
      left; left
      rw [s,show dw f (n+1)=dw f n by omega,show dc f (n+1)=dc f n by omega]
      exact List.mem_map.mpr ⟨_,prev,rfl⟩
    · rw [s,Int.sub_zero,Int.one_mul] at v
      left; right
      rw [s,show dw f (n+1)-weight n=dw f n by omega,show dc f (n+1)-1=dc f n by omega]
      exact List.mem_map.mpr ⟨_,prev,rfl⟩
    · rw [s,show (1:Int)- -1=2 by decide] at v
      right
      rw [s,show dw f (n+1)-2*weight n=dw f n by omega,show dc f (n+1)-2=dc f n by omega]
      exact List.mem_map.mpr ⟨_,prev,rfl⟩

def tinyFork (r z : Nat) := tinyWords (K r) (retained z+weight (K r)-50) ((z:Int)-3)

theorem tiny_fork {r z : Nat} {f : Sign} (a : Fork r z f) :
    word f (K r) ∈ tinyFork r z := by
  unfold tinyFork
  rw [←a.2.1,←a.2.2]
  exact tiny_complete a.1

#print axioms word_eq
#print axioms wc_bounds
#print axioms tiny_complete
#print axioms tiny_fork
end CGGap
