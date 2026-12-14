import GapOverlap
namespace CGGap
open BohmanWindow ConwayGuy JungPersistence
open PairCode

theorem shared_rejoin {m : Nat} {p : PairCode.Pair} (hm : 1≤m)
    (a : within (core (N m) (N m)) p) : shared (rejoin m p)=shared p := by
  let n := N m
  let x := cgU n-JungEntry.delta m
  let y := JungEntry.y n m
  have kn := (bias_thresholds_ordered hm).1
  have nd := List.nodup_cons.mp (replacement_nodup hm (Nat.le_of_lt kn))
  have nx : x∉p.1 := fun e => (List.nodup_cons.mp nd.2).1 (a.1.subset e)
  have ny : y∉x::p.2 := fun e => nd.1 ((a.2.cons₂ x).subset e)
  have eq : p.1.filter (x::p.2).contains=p.1.filter p.2.contains := by
    apply List.filter_congr
    intro i h
    have ne : i≠x := by intro e; subst i; contradiction
    apply Bool.eq_iff_iff.mpr
    simp [List.contains_iff_mem,ne]
  change ((y::p.1).filter (x::p.2).contains).length=(p.1.filter p.2.contains).length
  rw [List.filter_cons,if_neg (fun e => ny (List.contains_iff_mem.mp e)),eq]

theorem pair_sizes {m : Nat} {f : Sign} {p : PairCode.Pair} (hm : 1≤m)
    (e : f∈startList m) (mem : p∈PairCode.decode (N m) f (N m)) :
    let a := (rejoin m p).1.length-shared (rejoin m p)
    let b := (rejoin m p).2.length-shared (rejoin m p)
    a+b+blanks f (N m)=N m ∧ a=b+1 := by
  have kn := (bias_thresholds_ordered hm).1
  have size := entry_floor hm
  have nd := replacement_nodup hm (Nat.le_of_lt kn)
  have coreNd := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
  have adm := (start_list_sound hm e).1.1
  have w := code_size (Nat.le_refl _) adm coreNd mem
  rw [core_length (by omega)] at w
  have small := (decode_sound (Nat.le_refl _) adm mem).1
  have c := shared_rejoin hm small
  have pair : rejoin m p∈collisionPairs m :=
    List.mem_map.mpr ⟨p,List.mem_flatMap.mpr ⟨f,e,mem⟩,rfl⟩
  obtain ⟨⟨a,b,ne,s⟩,y,_⟩ := (pairs_iff (A:=(rejoin m p).1) (B:=(rejoin m p).2) hm).mp pair
  have g := (size_spectrum hm (Nat.le_of_lt kn) _).mp
    (show SizeGap m (N m) (((rejoin m p).1.length:Int)-(rejoin m p).2.length) from
      ⟨_,_,a,b,ne,s,y,rfl⟩)
  have ord := (bias_thresholds_ordered hm).2
  have t := shared_le p
  have u := shared_bound (k:=p.2) (small.1.nodup coreNd)
  dsimp only
  rw [c]
  simp only [rejoin,List.length_cons] at g ⊢
  change shared p≤p.2.length at u
  omega

theorem first_dimension_size {m : Nat} (hm : 2≤m) :
    N m=T m+4*m+14 := by
  rw [start_dimensions hm]
  change T (m+3+1)+4=_
  rw [tri_step,tri_step (m+2),tri_step (m+1),tri_step m]
  omega

/-- Sizes after removing the intersection, with the larger new element
on the first side. -/
theorem reduced_sizes {m : Nat} {A B : List Nat} (hm : 1≤m)
    (h : IsCollision m A B) (y : JungEntry.y (N m) m∈A) :
    let a := A.length-shared (A,B)
    let b := B.length-shared (A,B)
    if m=1 then a=10 ∧ b=9 else
      (a=2*m+8 ∧ b=2*m+7) ∨ (a=2*m+9 ∧ b=2*m+8) := by
  have mem : (A,B)∈collisionPairs m := by
    rcases (pairs_orientation hm).1.mp h with e|e
    · exact e
    exact False.elim (((pairs_iff hm).mp e).2.2 y)
  obtain ⟨p,k,eq⟩ := List.mem_map.mp mem
  obtain ⟨f,e,d⟩ := List.mem_flatMap.mp k
  have size := pair_sizes hm e d
  rw [eq] at size
  dsimp only at size ⊢
  split
  · next x =>
      subst m
      rw [startList,if_pos rfl,List.mem_singleton] at e
      rw [e,show blanks firstRow (N 1)=1 by decide +kernel,show N 1=20 by rfl] at size
      omega
  next x =>
    have last := first_dimension_size (by omega : 2≤m)
    have free := blank_alternatives (by omega : 2≤m) (start_list_sound hm e).1
    omega

#print axioms shared_rejoin
#print axioms pair_sizes
#print axioms first_dimension_size
#print axioms reduced_sizes
end CGGap
