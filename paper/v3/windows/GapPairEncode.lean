import GapPairDecode
namespace CGGap.PairCode
open BohmanWindow ConwayGuy JungPersistence

/-- Every pair of real core subsets has a code, shared entries included. -/
theorem decode_full {n j : Nat} {p : Pair} (le : j≤n) (a : within (core n j) p) :
    ∃ f, Early.Admissible n f ∧ p∈decode n f j := by
  induction j generalizing p with
  | zero =>
    obtain ⟨x,y⟩ := a
    simp [core] at x y
    exact ⟨fun _ => 0,⟨fun i l => by simp,rfl,rfl⟩,
      List.mem_singleton.mpr (Prod.ext x y)⟩
  | succ j ih =>
    rw [core] at a
    by_cases s : j=0 ∨ j=2
    · rw [if_pos s] at a
      obtain ⟨f,t,h⟩ := ih (by omega) a
      exact ⟨f,t,by rwa [decode,if_pos s]⟩
    rw [if_neg s] at a
    obtain ⟨d,q,k,rfl⟩ := split_pair a
    obtain ⟨f,t,h⟩ := ih (by omega) k
    let u : Sign := fun i => if i=j then sign d else f i
    have eq : word f j=word u j := word_eq.mpr
      (fun i l => by simp [u,show i≠j by omega])
    have b : Early.Admissible n u := by
      refine ⟨?_,by simp [u,show 0≠j by omega,t.2.1],by simp [u,show 2≠j by omega,t.2.2]⟩
      intro i l
      unfold u; split
      · exact sign_unit d
      exact t.1 _ l
    refine ⟨u,b,?_⟩
    rw [decode,if_neg s,←decode_congr eq]
    exact (draw_mem (b.1 j (by omega))).mpr ⟨d,q,h,by simp [u],rfl⟩

def corePairs (m : Nat) :=
  (startList m).flatMap (fun f => decode (N m) f (N m))

theorem corePairs_length (m : Nat) : (corePairs m).length=expandedCount m := by
  rw [corePairs,List.length_flatMap,expandedCount,tally]
  simp only [decode_length]

theorem corePairs_nd {m : Nat} (hm : 1≤m) : (corePairs m).Nodup := by
  have kn := (bias_thresholds_ordered hm).1
  have nd := (List.nodup_cons.mp (List.nodup_cons.mp
    (replacement_nodup hm (Nat.le_of_lt kn))).2).2
  have ok {f : Sign} (h : f∈startList m) := (start_list_sound hm h).1.1
  unfold corePairs List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro f h
    exact decode_nd (Nat.le_refl _) (ok h) nd
  · have words := start_words_nodup hm
    rw [startWords,List.Nodup,List.pairwise_map] at words
    apply List.Pairwise.imp_of_mem _ words
    intro f u h k ne p s q t e
    subst q
    exact ne (decode_unique (Nat.le_refl _) (ok h) (ok k) nd s t)

theorem corePairs_iff {m : Nat} {p : Pair} (hm : 1≤m) :
    p∈corePairs m ↔ within (core (N m) (N m)) p ∧ diff p= -GapRollback.target m := by
  constructor
  · intro h
    obtain ⟨f,e,t⟩ := List.mem_flatMap.mp h
    have hit := (start_list_sound hm e).1
    obtain ⟨a,w⟩ := decode_sound (Nat.le_refl _) hit.1 t
    exact ⟨a,w.trans hit.2⟩
  · rintro ⟨a,w⟩
    obtain ⟨f,adm,k⟩ := decode_full (Nat.le_refl _) a
    have t := (decode_sound (Nat.le_refl _) adm k).2
    have g : GapRollback.Gap (N m) (GapRollback.target m) f := ⟨adm,t.symm.trans w⟩
    obtain ⟨u,h,e⟩ := List.mem_map.mp ((start_word_iff hm).mpr g)
    exact List.mem_flatMap.mpr ⟨u,h,by rwa [decode_congr e]⟩

#print axioms decode_full
#print axioms corePairs_length
#print axioms corePairs_nd
#print axioms corePairs_iff
end CGGap.PairCode
