import GapFamilyCounts
namespace CGGap.PairCode
open BohmanWindow ConwayGuy JungPersistence

def shared (p : Pair) := (p.1.filter p.2.contains).length
def distance (p : Pair) := p.1.length+p.2.length-2*shared p

theorem shared_le (p : Pair) : shared p≤p.1.length := List.length_filter_le _ _

theorem shared_bound {l k : List Nat} (nd : l.Nodup) :
    shared (l,k)≤k.length := by
  induction l generalizing k with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨out,h⟩ := List.nodup_cons.mp nd
    by_cases e : a∈k
    · have q : l.filter (k.erase a).contains=l.filter k.contains := by
        apply List.filter_congr
        intro i m
        have t : i≠a := by intro z; subst i; contradiction
        apply Bool.eq_iff_iff.mpr
        rw [List.contains_iff_mem,List.contains_iff_mem,List.mem_erase_of_ne t]
      have lim := ih h (k:=k.erase a)
      unfold shared at *
      dsimp only at *
      rw [q,List.length_erase_of_mem e] at lim
      have := List.length_pos_of_mem e
      rw [List.filter_cons_of_pos (List.contains_iff_mem.mpr e),List.length_cons]
      omega
    simpa [shared,List.contains_iff_mem,e] using ih h (k:=k)

theorem shared_put {p : Pair} {x : Nat} (d : Bits) (l : x∉p.1) (r : x∉p.2) :
    shared (put x d p)=shared p+(if d.1=true ∧ d.2=true then 1 else 0) := by
  have eq : p.1.filter (x::p.2).contains=p.1.filter p.2.contains := by
    apply List.filter_congr
    intro i h
    have ne : i≠x := by intro e; subst i; contradiction
    apply Bool.eq_iff_iff.mpr
    simp [List.contains_iff_mem,ne]
  rcases d with ⟨_|_,_|_⟩ <;>
    simp [shared,put,add,List.contains_iff_mem,r,eq]

theorem score_put {p : Pair} {x : Nat} (d : Bits) (l : x∉p.1) (r : x∉p.2) :
    (put x d p).1.length+(put x d p).2.length+2*shared p =
      p.1.length+p.2.length+2*shared (put x d p)+(if sign d=0 then 0 else 1) := by
  rw [shared_put _ l r]
  rcases d with ⟨_|_,_|_⟩ <;> simp [put,add,sign] <;> omega

theorem code_size {n j : Nat} {f : Sign} {p : Pair} (le : j≤n)
    (a : Early.Admissible n f) (nd : (core n j).Nodup) (m : p∈decode n f j) :
    p.1.length+p.2.length+blanks f j=(core n j).length+2*shared p := by
  induction j generalizing p with
  | zero =>
    rw [decode,List.mem_singleton] at m
    subst p; rfl
  | succ j ih =>
    rw [core] at nd
    rw [decode] at m
    rw [core,blanks]
    by_cases s : j=0 ∨ j=2
    · rw [if_pos s] at m nd
      rw [if_pos s,if_pos (Or.inl s),Nat.add_zero]
      exact ih (by omega) nd m
    rw [if_neg s] at nd m
    rw [if_neg s,List.length_cons]
    obtain ⟨nx,k⟩ := List.nodup_cons.mp nd
    obtain ⟨d,q,h,e,rfl⟩ := (draw_mem (a.1 j (by omega))).mp m
    have c := (decode_sound (by omega : j≤n) a h).1
    have u := score_put d (x:=cgU n-cgU j)
      (fun z => nx (c.1.subset z)) (fun z => nx (c.2.subset z))
    have z := ih (by omega) k h
    rw [e] at u
    split <;> split at u <;> omega

#print axioms shared_le
#print axioms shared_bound
#print axioms shared_put
#print axioms score_put
#print axioms code_size
end CGGap.PairCode
