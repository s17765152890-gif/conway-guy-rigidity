import GapDoubleShift
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy DigitTransfer JungPersistence

/-- Threshold for the first exchange with an excess of one core element
on the side containing the smaller of the new entries. -/
def opposite (m : Nat) := T (m+7)+1

theorem start_bracket {m : Nat} (hm : 1≤m) : T (m+4)<N m ∧ N m≤T (m+5) := by
  by_cases e : m=1
  · subst m; decide
  rw [N,if_neg e]
  have := tri_step (m+4)
  change T (m+4)<T (m+4)+4 ∧ T (m+4)+4≤T (m+4+1)
  omega

theorem Exchange.breaks {n h : Nat} {v : Vec} (ex : Exchange h n v) (hn : 19≤n)
    (lo : 10≤h) : ∃ i, 14≤i ∧ i≤n ∧ rho v n i≤0 := by
  apply Classical.byContradiction; intro no
  have pos (i : Nat) (l : 14≤i) (u : i≤n) : 0<rho v n i := by
    by_cases e : rho v n i≤0
    · exact False.elim (no ⟨_,l,u,e⟩)
    omega
  have goal : Anchor (dot n v) (v 1) := Or.inl (Or.inl ⟨ex.target,ex.start⟩)
  have s := ex.ordinary (by omega : 10≤n) lo
  have u := ex.up 10 (by decide) (by omega)
  have s11 := ex.up 11 (by decide) (by omega)
  have s12 := ex.up 12 (by decide) (by omega)
  simp only [Nat.reduceAdd] at u s11 s12
  obtain ⟨fr,first⟩ := firstFrame hn ⟨s.fixed,s.step⟩ (by omega) s11 s12
  rw [first,←first_rho v (by omega : 1≤n)] at goal
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12⟩ := fr
  have p8 := pos 14 (by decide) (by omega)
  have p9 := pos 15 (by decide) (by omega)
  have p10 := pos 16 (by decide) (by omega)
  have p10' := pos 17 (by decide) (by omega)
  have p11 := pos 18 (by decide) (by omega)
  have p12 := pos 19 (by decide) (by omega)
  have e := inc2 v (by decide : 10≤15) (by omega : 15+2≤n)
    (endpoint (by decide) (by decide)) (endpoint (by decide) (by decide))
  rw [e] at u
  simp only [Nat.reduceAdd] at u
  apply frame_targets goal a1 a2 a3 a4 a5 a6 a7 <;> omega

/-- This is a cut of the given path. For a path encoded from a specific
coefficient row it recovers a prefix of that very same row. -/
theorem Exchange.reverse_cut {m n : Nat} {v : Vec} (hm : 1≤m) (late : N m≤n)
    (ex : Exchange (JungEntry.K m) n v) (last : v n=1) :
    ∃ k, m+5≤k ∧ T (k+2)<n ∧ v (T k)= -1 ∧ dot (T k) v=dot n v := by
  obtain ⟨big,_,ng,_,_⟩ := late_indices hm late
  obtain ⟨i,lo,hi,neg⟩ := ex.breaks big (entry_floor hm)
  obtain ⟨b,lb,ub,bk,pos⟩ := last_bad (rho v n) hi neg
  have bg : b<g n := by
    by_cases e : g n≤b
    · have := tail_above (by omega : 0<v n) ex.regular e (by omega) ub; omega
    omega
  obtain ⟨k,floor,eqt,negk,eq,_⟩ :=
    upper_shape ex.up (by omega : 15≤b+1) bg bk pos (by rw [ex.target]; decide)
  have small : T (k+2)<n := by
    by_cases e : n≤T (k+2)
    · have ce := c_tri (show 1≤k+1 by omega)
      have : g n≤T (k+1) := max_iff.mp (by rw [ce]; exact e)
      omega
    omega
  have le := tri_mono (show k≤k+2 by omega)
  have floor' : 8≤T k := Nat.le_trans (by decide : 8≤T 4) (tri_mono floor)
  have part := ex.short (by omega : T k≤n) eq
  have lower := part.late hm floor'
  have br := start_bracket hm
  have high : m+5≤k := by
    by_cases e : k≤m+4
    · have := tri_mono e; omega
    omega
  have lt : JungEntry.K m<T k := tri_strict (by omega : m+3<k)
  have earlier := (gap_exchange hm lt (-v (T k))).mpr ⟨v,part,by omega⟩
  obtain ⟨f,u,c⟩ := earlier
  have ep := entry_before hm
  have := bias_range_full hm (by omega : Early.E m≤T k) u
  exact ⟨k,high,small,by omega,eq⟩

/-- A reverse-oriented exchange contains a triangular, forward-oriented
exchange as an exact prefix, at least two triangular steps earlier. -/
theorem reverse_prefix {m n : Nat} (hm : 1≤m) (kn : JungEntry.K m≤n)
    (hit : GapAt m n (-1)) :
    ∃ k, m+5≤k ∧ T (k+2)<n ∧ GapAt m (T k) 1 := by
  have late := hit.late hm kn
  obtain ⟨_,below,_,_,_⟩ := late_indices hm late
  obtain ⟨v,ex,last⟩ := (gap_exchange hm below (-1)).mp hit
  obtain ⟨k,high,small,neg,eq⟩ := ex.reverse_cut hm late (by omega)
  have le := tri_mono (show k≤k+2 by omega)
  have lt : JungEntry.K m<T k := tri_strict (by omega : m+3<k)
  exact ⟨k,high,small,(gap_exchange hm lt _).mpr ⟨v,ex.short (by omega) eq,neg⟩⟩

theorem reverse_bound {m n : Nat} (hm : 1≤m) (kn : JungEntry.K m≤n)
    (hit : GapAt m n (-1)) : opposite m≤n := by
  obtain ⟨k,hi,lo,_⟩ := reverse_prefix hm kn hit
  have := tri_mono (show m+7≤k+2 by omega)
  unfold opposite; omega

#print axioms start_bracket
#print axioms Exchange.breaks
#print axioms Exchange.reverse_cut
#print axioms reverse_prefix
#print axioms reverse_bound
end CGGap
