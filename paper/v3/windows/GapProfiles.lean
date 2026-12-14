import GapBinomialSlots
namespace CGGap
open BohmanWindow ConwayGuy JungPersistence PairCode

/-- A root is scored by the number of choices of a common subset of size k.
The test function w may select just one reduced pair of sizes. -/
def rootLevel (m k : Nat) (w : Nat → Nat) (x : List Int) :=
  let z := T m-1-fee x
  w z*binom z k

def levelSum (m k : Nat) (w : Nat → Nat) :=
  tally (fun p : PairCode.Pair => if shared p=k then w (N m-PairCode.distance p) else 0)
    (collisionPairs m)

theorem distance_row {m : Nat} {f : Sign} {p : PairCode.Pair} (hm : 1≤m)
    (h : f∈startList m) (mem : p∈PairCode.decode (N m) f (N m)) :
    PairCode.distance (rejoin m p)+blanks f (N m)=N m := by
  have size := pair_sizes hm h mem
  have c := (decode_sound (Nat.le_refl _) (start_list_sound hm h).1.1 mem).1
  have nd := (List.nodup_cons.mp (List.nodup_cons.mp (replacement_nodup hm
    (Nat.le_of_lt (bias_thresholds_ordered hm).1))).2).2
  have l := shared_le p
  have u : shared p≤p.2.length := shared_bound (k:=p.2) (c.1.nodup nd)
  rw [PairCode.distance,shared_rejoin hm c]
  dsimp only at size
  rw [shared_rejoin hm c] at size
  simp only [rejoin,List.length_cons] at size ⊢
  omega

theorem level_decode {m : Nat} (hm : 1≤m) (k : Nat) (w : Nat → Nat) :
    levelSum m k w=tally (fun f => w (blanks f (N m))*binom (blanks f (N m)) k)
      (startList m) := by
  have nd := (List.nodup_cons.mp (List.nodup_cons.mp (replacement_nodup hm
    (Nat.le_of_lt (bias_thresholds_ordered hm).1))).2).2
  rw [levelSum,collisionPairs,tally_map,corePairs,tally_flat]
  apply tally_congr
  intro f h
  have adm := (start_list_sound hm h).1.1
  rw [←decode_level (Nat.le_refl _) adm nd k,selectN,←tally_scale]
  apply tally_congr
  intro p t
  have co := (decode_sound (Nat.le_refl _) adm t).1
  have d := distance_row hm h t
  rw [shared_rejoin hm co,show N m-PairCode.distance (rejoin m p)=blanks f (N m) by omega]
  split <;> simp

theorem level_closed {m : Nat} (hm : 2≤m) (k : Nat) (w : Nat → Nat) :
    (levelSum m k w:Int)=
      ((w (T m-1)*binom (T m-1) k:Int))*(reflCount (m-2) 1+reflCount (m-2) 2)+
      ((w (T m-3)*binom (T m-3) k:Int))*reflCount (m-2) 2 := by
  have r := reflection (rootLevel m k w) (m-2)
  rw [show m-2+5=m+3 by omega] at r
  have e : levelSum m k w=score (rootLevel m k w) (m+3) (H (m+3)+1) := by
    rw [level_decode (by omega : 1≤m),startList,if_neg (by omega : m≠1),tally_map,score]
    apply tally_congr
    intro f h
    have d := blanks_attach hm h
    unfold rootLevel
    rw [show T m-1-fee (word f 10)=blanks (attach m f) (N m) by omega]
  rw [e,r]
  simp only [rootLevel,show fee (word rootA 10)=0 by decide +kernel,
    show fee (word rootB 10)=2 by decide +kernel,show fee (word rootC 10)=0 by decide +kernel,
    Nat.sub_zero,show T m-1-2=T m-3 by omega,Int.natCast_mul,Int.add_mul,Int.mul_add]
  omega

theorem intersections {m : Nat} (hm : 2≤m) (k : Nat) :
    (((collisionPairs m).filter (fun p => decide (shared p=k))).length:Int)=
      (binom (T m-1) k:Int)*(reflCount (m-2) 1+reflCount (m-2) 2)+
      (binom (T m-3) k:Int)*reflCount (m-2) 2 := by
  rw [←selectN_eq]
  simpa only [levelSum,selectN,Int.natCast_one,Int.one_mul] using
    level_closed hm k (fun _ => 1)

theorem disjoint_count {m : Nat} (hm : 1≤m) :
    (((collisionPairs m).filter (fun p => decide (shared p=0))).length:Int)=rowFormula m := by
  by_cases e : m=1
  · subst m; decide +kernel
  rw [intersections (by omega : 2≤m),rowFormula,if_neg e,binom.eq_1,binom.eq_1]
  omega

#print axioms distance_row
#print axioms level_decode
#print axioms level_closed
#print axioms intersections
#print axioms disjoint_count
end CGGap
