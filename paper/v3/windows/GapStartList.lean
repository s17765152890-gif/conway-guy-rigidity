import GapTreeCount
namespace CGGap
open BohmanWindow ConwayGuy JungPersistence

/-- Original orientation. The row for m=1 is the unique one at 20. -/
def firstRow := readRow [0,-1,0,0,-1,1,-1,-1,-1,1,-1,-1,-1,1,1,1,1,1,1,1]

theorem first_row_ok : HitRow 1 (N 1) 1 firstRow := by
  apply hitRow_iff.mpr
  have small : ∀ i : Fin 20, -1≤firstRow i ∧ firstRow i≤1 := by decide +kernel
  exact ⟨⟨fun i h => small ⟨i,h⟩,rfl,rfl⟩,by decide +kernel,by decide +kernel⟩

theorem first_row_unique {f : Sign} (h : HitRow 1 (N 1) 1 f) :
    word f 20=word firstRow 20 := by
  obtain ⟨a,c,x⟩ := hitRow_iff.mp h
  have w : dw f 20=4458 := by
    unfold dw; change moment f weight 20=_ at x; rw [x]; decide +kernel
  have k : dc f 20=17 := by
    unfold dc; change moment f unitWeight 20=1 at c; rw [c]; decide +kernel
  have eq : tinyWords 20 4458 17=[word firstRow 20] := by decide +kernel
  have t := tiny_complete (n:=20) a
  rw [w,k,eq] at t; exact List.mem_singleton.mp t

def attach (m : Nat) (f : Sign) : Sign := fun i =>
  if i<JungEntry.K m then -f i else if i<JungEntry.K m+2 then -1 else 1

def startList (m : Nat) :=
  if m=1 then [firstRow] else
    (trees (m+3) (H (m+3)+1)).map (attach m)

def startWords (m : Nat) := (startList m).map (fun f => word f (N m))

def startCount (m : Nat) :=
  if m=1 then 1 else branchCount (m+3) (H (m+3)+1)

theorem attach_prefix {m : Nat} (f : Sign) :
    word f (K (m+3))=word (fun i => -attach m f i) (K (m+3)) := by
  apply word_eq.mpr
  intro i l
  change i<JungEntry.K m at l
  simp [attach,l]

theorem start_list_sound {m : Nat} {f : Sign} (hm : 1≤m) (e : f∈startList m) :
    HitRow m (N m) 1 f := by
  unfold startList at e
  by_cases t : m=1
  · rw [if_pos t] at e
    rw [List.mem_singleton.mp e,t]; exact first_row_ok
  rw [if_neg t] at e
  obtain ⟨u,v,rfl⟩ := List.mem_map.mp e
  have a := tree_sound (by omega : 4≤m+3) v
  have := (sizes (by omega : 5≤m+3))
  apply (start_fork (by omega)).mpr
  refine ⟨a.of_word (by omega) (attach_prefix u),?_,?_,?_⟩
  · simp [attach]
  · simp [attach,show ¬JungEntry.K m+1<JungEntry.K m by omega]
  · intro i l u
    simp [attach,show ¬i<JungEntry.K m by omega,show ¬i<JungEntry.K m+2 by omega]

theorem start_list_complete {m : Nat} {f : Sign} (hm : 1≤m) (e : HitRow m (N m) 1 f) :
    word f (N m)∈startWords m := by
  unfold startWords startList
  by_cases t : m=1
  · subst m; rw [if_pos rfl,show N 1=20 by rfl,first_row_unique e]; exact List.mem_cons_self
  obtain ⟨a,h,k,x⟩ := (start_fork (by omega : 2≤m)).mp e
  have size := sizes (by omega : 5≤m+3)
  obtain ⟨u,g,y⟩ := List.mem_map.mp (tree_complete (by omega) (by omega) (by omega) a)
  rw [if_neg t]
  refine List.mem_map.mpr ⟨attach m u,List.mem_map.mpr ⟨u,g,rfl⟩,word_eq.mpr ?_⟩
  intro i l
  unfold attach
  split
  · next d => have c := word_eq.mp y i d; omega
  split
  · next d =>
      rcases (show i=JungEntry.K m ∨ i=JungEntry.K m+1 by omega) with rfl|rfl <;> omega
  exact (x i (by omega) l).symm

#print axioms first_row_ok
#print axioms first_row_unique
#print axioms attach_prefix
#print axioms start_list_sound
#print axioms start_list_complete
end CGGap
