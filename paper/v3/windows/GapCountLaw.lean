import GapStartList
namespace CGGap
open BohmanWindow ConwayGuy JungPersistence

theorem HitRow.of_word {m n : Nat} {b : Int} {f u : Sign} (t : HitRow m n b f)
    (h : 3≤n) (e : word f n=word u n) : HitRow m n b u := by
  obtain ⟨a,c,v⟩ := hitRow_iff.mp t
  exact hitRow_iff.mpr ⟨admissible_congr h a e,by rwa [←moment_same (word_eq.mp e)],
    by rwa [←moment_same (word_eq.mp e)]⟩

theorem start_word_iff {m : Nat} {f : Sign} (hm : 1≤m) :
    word f (N m)∈startWords m ↔ GapRollback.Gap (N m) (GapRollback.target m) f := by
  obtain ⟨kn,b⟩ := bias_thresholds_ordered hm
  have size := entry_floor hm
  constructor
  · intro e
    obtain ⟨g,x,k⟩ := List.mem_map.mp e
    exact ((start_list_sound hm x).of_word (by omega) k).1
  · intro h
    have t := (bias_spectrum hm (Nat.le_of_lt kn) _).mp
      (show GapAt m (N m) (moment f unitWeight (N m)) from ⟨f,h,rfl⟩)
    exact start_list_complete hm ⟨h,by omega⟩

theorem start_words_nodup {m : Nat} (hm : 1≤m) : (startWords m).Nodup := by
  unfold startWords startList
  by_cases e : m=1
  · rw [if_pos e]; simp
  rw [if_neg e,List.map_map]
  have cut := (bias_thresholds_ordered hm).1
  have nd := tree_nodup (by omega : 4≤m+3) (H (m+3)+1)
  unfold treeWords List.Nodup at nd
  rw [List.pairwise_map] at nd
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ nd
  intro f u ne k
  apply ne
  apply word_eq.mpr
  intro i l
  change i<JungEntry.K m at l
  have a : attach m f i=attach m u i := word_eq.mp k i (by omega)
  simpa [attach,l] using a

theorem start_length {m : Nat} (hm : 1≤m) : (startWords m).length=startCount m := by
  unfold startWords startList startCount
  by_cases e : m=1
  · rw [if_pos e,if_pos e]; rfl
  rw [if_neg e,if_neg e,List.length_map,List.length_map]
  have := tree_length (by omega : 4≤m+3) (H (m+3)+1)
  rwa [treeWords,List.length_map] at this

/-- Complete, nonredundant generation of all first-collision signed rows.
Word equality deliberately forgets all coordinates at or beyond N. -/
theorem first_rows {m : Nat} (hm : 1≤m) :
    (startWords m).Nodup ∧ (startWords m).length=startCount m ∧
    ∀ f, word f (N m)∈startWords m ↔ GapRollback.Gap (N m) (GapRollback.target m) f :=
  ⟨start_words_nodup hm,start_length hm,fun _ => start_word_iff hm⟩

theorem first_counts :
    [1,2,3,4,5,6,7,8].map startCount=[1,3,11,37,124,420,1441,5005] := by
  decide +kernel

#print axioms HitRow.of_word
#print axioms start_word_iff
#print axioms start_words_nodup
#print axioms start_length
#print axioms first_rows
#print axioms first_counts
end CGGap
