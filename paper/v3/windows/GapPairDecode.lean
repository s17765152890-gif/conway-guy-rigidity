import GapPairCode
namespace CGGap.PairCode
open BohmanWindow ConwayGuy JungPersistence

def decode (n : Nat) (f : Sign) : Nat → List Pair
  | 0 => [([],[])]
  | j+1 =>
    if j=0 ∨ j=2 then decode n f j
    else draw (cgU n-cgU j) (f j) (decode n f j)

theorem decode_length (n : Nat) (f : Sign) (j : Nat) :
    (decode n f j).length=2^blanks f j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [decode,blanks]
    by_cases s : j=0 ∨ j=2
    · rw [if_pos s,if_pos (Or.inl s),Nat.add_zero,ih]
    rw [if_neg s,draw_length,ih]
    by_cases e : f j=0
    · rw [if_neg (by simp [s,e] : ¬((j=0 ∨ j=2) ∨ f j≠0)),if_pos e,Nat.pow_succ]
    rw [if_pos (Or.inr e),if_neg e,Nat.add_zero,Nat.mul_one]

theorem decode_sound {n j : Nat} {f : Sign} {p : Pair} (le : j≤n)
    (a : Early.Admissible n f) (m : p∈decode n f j) :
    within (core n j) p ∧ diff p=Early.val n f j := by
  induction j generalizing p with
  | zero =>
    rw [decode,List.mem_singleton] at m
    rw [m]; exact ⟨⟨List.Sublist.refl _,List.Sublist.refl _⟩,rfl⟩
  | succ j ih =>
    rw [decode] at m
    rw [core,Early.val]
    by_cases s : j=0 ∨ j=2
    · have e : f j=0 := by rcases s with rfl|rfl; exact a.2.1; exact a.2.2
      rw [if_pos s] at m
      rw [if_pos s,e,Int.zero_mul,Int.add_zero]
      exact ih (by omega) m
    rw [if_neg s] at m
    rw [if_neg s]
    obtain ⟨d,q,h,e,rfl⟩ := (draw_mem (a.1 j (by omega))).mp m
    obtain ⟨c,w⟩ := ih (by omega) h
    refine ⟨⟨add_subset _ _ c.1,add_subset _ _ c.2⟩,?_⟩
    have v := cgU_mono (by omega : j≤n)
    rw [put_diff,w,e,Int.ofNat_sub v]
    rfl

theorem decode_nd {n j : Nat} {f : Sign} (le : j≤n) (a : Early.Admissible n f)
    (nd : (core n j).Nodup) : (decode n f j).Nodup := by
  induction j with
  | zero => simp [decode]
  | succ j ih =>
    rw [core] at nd
    rw [decode]
    by_cases s : j=0 ∨ j=2
    · rw [if_pos s] at nd
      rw [if_pos s]; exact ih (by omega) nd
    rw [if_neg s] at nd
    rw [if_neg s]
    obtain ⟨nx,t⟩ := List.nodup_cons.mp nd
    exact draw_nd _ (ih (by omega) t) nx
      (fun _ h => (decode_sound (by omega : j≤n) a h).1)

theorem decode_unique {n j : Nat} {f u : Sign} {p : Pair} (le : j≤n)
    (a : Early.Admissible n f) (b : Early.Admissible n u) (nd : (core n j).Nodup)
    (m : p∈decode n f j) (k : p∈decode n u j) : word f j=word u j := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih =>
    rw [core] at nd
    rw [decode] at m k
    rw [word,word]
    by_cases s : j=0 ∨ j=2
    · rw [if_pos s] at m k nd
      have e : f j=u j := by rcases s with rfl|rfl; rw [a.2.1,b.2.1]; rw [a.2.2,b.2.2]
      rw [e,ih (by omega) nd m k]
    rw [if_neg s] at m k nd
    obtain ⟨nx,t⟩ := List.nodup_cons.mp nd
    obtain ⟨d,q,h,e,rfl⟩ := (draw_mem (a.1 j (by omega))).mp m
    obtain ⟨d',q',h',e',same⟩ := (draw_mem (b.1 j (by omega))).mp k
    obtain ⟨rfl,rfl⟩ := put_inj nx (decode_sound (by omega) b h').1
      (decode_sound (by omega) a h).1 same
    rw [←e,←e',ih (by omega) t h h']

theorem decode_congr {n j : Nat} {f u : Sign} (e : word f j=word u j) :
    decode n f j=decode n u j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [word,word,List.cons.injEq] at e
    rw [decode,decode,e.1,ih e.2]

#print axioms decode_length
#print axioms decode_sound
#print axioms decode_nd
#print axioms decode_unique
#print axioms decode_congr
end CGGap.PairCode
