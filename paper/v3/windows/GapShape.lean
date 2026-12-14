import GapHighLow
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

theorem tri_strict {i j : Nat} (h : i<j) : T i<T j := by
  have a := tri_step i
  have b := tri_mono (show i+1≤j by omega)
  omega

theorem tri_le_iff {i j : Nat} : T i≤T j ↔ i≤j := by
  constructor
  · intro h
    by_cases e : i≤j
    · exact e
    · have := tri_strict (show j<i by omega); omega
  · exact tri_mono

theorem g_block (k l : Nat) (hl : l≤k+1) :
    g (T (k+1)+2+l)=T k+l+1 := by
  have h := guide_block k l hl
  let i := T (k+1)+2+l
  have a := cgR_le (by dsimp [i]; omega : 2≤i)
  have b := cgR_ge_two (by dsimp [i]; omega : 2≤i)
  change i-cgR i = T k+l at h
  change g i=_
  simp only [g,BohmanWindow.b,if_neg (show ¬i<2 by dsimp [i]; omega)]
  omega

theorem c_interior (k l : Nat) (hl : l≤k) :
    c (T k+1+l)=T (k+1)+2+l := by
  apply endpoint
  · rw [g_block k l (by omega)]; omega
  · rw [show T (k+1)+2+l+1=T (k+1)+2+(l+1) by omega,g_block k (l+1) (by omega)]
    omega

theorem c_tri {k : Nat} (hk : 1≤k) : c (T k)=T (k+1) := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have e := c_interior p p (by omega)
  rw [show T p+1+p=T (p+1) by have := tri_step p; omega,
    show T (p+1)+2+p=T (p+1+1) by have := tri_step (p+1); omega] at e
  exact e

/-- A double jump in the active front cannot lie strictly to the right of
    the cut because the entire remaining tail there agrees with v. -/
theorem cut_shape {m t : Nat} {v : Vec} (hv : Free m v)
    (ht : 15≤t) (tm : t≤g m) (bad : rho v m (t-1)≤0)
    (pos : ∀ j, t≤j → j≤m → 0<rho v m j)
    (target : dot m v=50 ∨ dot m v= -50) :
    ∃ p, 4≤p ∧ t=T (p+1)+1 ∧ v (T p)= -1 ∧ dot (T p) v=dot m v ∧
      (∀ j, T p<j → j≤m → v j=w v m t j) := by
  obtain ⟨floor,hm,neg,eq,same⟩ := last_cut v hv ht tm bad pos target
  let k := b t
  have big : 5≤k := by
    have base : cgR 15=6 := by decide
    have bnd := cgR_mono (by decide : 2≤15) ht
    unfold k b; rw [if_neg (by omega : ¬t<2)]; omega
  let p := k-1
  have a : k=p+1 := by dsimp [p]; omega
  have blk := (triangular_block (by omega : 1≤k) (i:=t)).mp (show b t=k from rfl)
  change T p+2≤t ∧ t≤T k+1 at blk
  have gval : g t=t-k := rfl
  have endT : t=T k+1 := by
    by_cases endpt : t=T k+1
    · exact endpt
    have on : t≤g m := tm
    have gp : g (T k+2) = T p+1 := by
      rw [a]; exact g_block p 0 (by omega)
    have mp : T k+2≤m := by
      by_cases e : T k+2≤m
      · exact e
      · have := mono (show m≤T k+2 by omega); omega
    have ca := c_tri (by omega : 1≤p)
    rw [←a] at ca
    have cb : c (T p+1)=T k+2 := by rw [a]; exact c_interior p 0 (by omega)
    have diff := drop_pair v (by omega : T p+1<t) (by omega : t<T k+2) mp
      (by omega : c (T p)=T k+2-2) cb (by omega) pos
    have un := tri_lower (by omega : 2≤p)
    have st := (hv.step (T p) (by omega) (by omega : T p<m)).2
    have tk := tri_step p
    rw [← a] at tk
    rw [same (T p) (by omega) (by omega),same (T p+1) (by omega) (by omega)] at st
    omega
  have tp := tri_step p
  rw [←a] at tp
  have ta : g t-1=T p := by omega
  rw [ta] at neg eq same
  exact ⟨p,by omega,by rwa [← a],neg,eq,same⟩

#print axioms cut_shape
end CGGap
