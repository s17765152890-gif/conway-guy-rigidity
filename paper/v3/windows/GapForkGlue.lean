import GapSmallWords
namespace CGGap
open BohmanWindow ConwayGuy JungPersistence

def glue (r z b : Nat) (f : Sign) : Sign := fun i =>
  if i<H r then f i else if i=H r then 1 else if i<z then 0
  else if i<b then 1 else if i=b then -1 else 0

theorem glue_tail {r z b : Nat} (f : Sign) (l : H r<z) (m : z≤b) (k : b<K r) :
    ForkTail r z b (glue r z b f) := by
  refine ⟨l,m,k,by simp [glue],?_,?_,?_,?_⟩
  · intro i a c
    simp [glue,show ¬i<H r by omega,show i≠H r by omega,c]
  · intro i a c
    simp [glue,show ¬i<H r by omega,show i≠H r by omega,show ¬i<z by omega,c]
  · simp [glue,show ¬b<H r by omega,show b≠H r by omega,show ¬b<z by omega]
  · intro i a c
    simp [glue,show ¬i<H r by omega,show i≠H r by omega,show ¬i<z by omega,
      show ¬i<b by omega,show i≠b by omega]

theorem ForkTail.glue_eq {r z b : Nat} {f u : Sign} (t : ForkTail r z b f)
    (e : word f (H r)=word u (H r)) :
    word f (K r)=word (glue r z b u) (K r) := by
  apply word_eq.mpr
  intro i k
  unfold glue
  split
  · next a => exact word_eq.mp e i a
  split
  · next a => rw [a,t.head]
  split
  · exact t.gap i (by omega) (by omega)
  split
  · exact t.ones i (by omega) (by omega)
  split
  · next a => rw [a,t.pivot]
  exact t.suffix i (by omega) k

theorem ForkTail.of_word {r z b : Nat} {f u : Sign} (t : ForkTail r z b f)
    (e : word f (K r)=word u (K r)) : ForkTail r z b u := by
  have a := t.left
  have d := t.mid
  have k := t.right
  have e' := word_eq.mp e
  refine ⟨a,d,k,?_,?_,?_,?_,?_⟩
  · rw [←e' _ (by omega),t.head]
  · intro i l h; rw [←e' i (by omega),t.gap i l h]
  · intro i l h; rw [←e' i (by omega),t.ones i l h]
  · rw [←e' b k,t.pivot]
  · intro i l h; rw [←e' i h,t.suffix i l h]

theorem admissible_congr {f u : Sign} {n : Nat} (h : 3≤n)
    (p : Early.Admissible n f) (e : word f n=word u n) : Early.Admissible n u := by
  have a := word_eq.mp e
  exact ⟨fun i k => by rw [←a _ k]; exact p.1 i k,by rw [←a _ (by omega),p.2.1],
    by rw [←a _ (by omega),p.2.2]⟩

theorem Fork.of_word {r z : Nat} {f u : Sign} (t : Fork r z f)
    (h : 3≤K r) (e : word f (K r)=word u (K r)) : Fork r z u := by
  obtain ⟨a,w,c⟩ := t
  unfold dw at w
  unfold dc at c
  exact ⟨admissible_congr h a e,by unfold dw; rwa [←moment_same (word_eq.mp e)],
    by unfold dc; rwa [←moment_same (word_eq.mp e)]⟩

theorem fork_glue {r z b : Nat} {f : Sign} (hr : 5≤r) (l : H r<z) (m : z≤b) (k : b<K r)
    (a : Fork (r-1) (b-r) f) : Fork r z (glue r z b f) := by
  have h := (sizes hr).1
  apply ((glue_tail f l m k).bridge hr).mpr
  apply a.of_word (show 3≤H r by omega)
  apply word_eq.mpr
  intro i e
  change i<H r at e
  simp [glue,e]

#print axioms glue_tail
#print axioms ForkTail.glue_eq
#print axioms ForkTail.of_word
#print axioms admissible_congr
#print axioms Fork.of_word
#print axioms fork_glue
end CGGap
