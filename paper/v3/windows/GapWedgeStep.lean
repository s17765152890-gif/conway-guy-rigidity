import GapWedge
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

theorem two_tri {r : Nat} (hr : 6≤r) :
    10≤H (r-1) ∧ g (H r)=H (r-1) ∧ c (H (r-1))=H r ∧ K (r-1)=H r := by
  have e : K (r-1)=H r := rfl
  have l := (sizes (by omega : 5≤r-1)).1
  by_cases t : r=6
  · subst r; decide
  obtain ⟨_,_,m,z,_⟩ := boundaries (by omega : 6≤r-1)
  exact ⟨l,m,z,e⟩

theorem triangle_front {r b : Nat} (hr : 6≤r) (hb : H r≤b) (bk : b≤K r) :
    H (r-1)≤g (b+1)-1 ∧ g (b+1)-1≤H r := by
  obtain ⟨_,_,x,_⟩ := two_tri hr
  obtain ⟨_,_,_,y,z⟩ := boundaries hr
  have hi := max_iff.mp (by omega : b+1≤c (H r+1))
  by_cases t : g (b+1)≤H (r-1)
  · have := max_iff.mpr t; omega
  omega

/-- Pass to the residual at the last interruption. Before its plateau
each old unit step falls by at least one. If the plateau begins beyond
h+1, its step at h falls by at least two. -/
theorem wedge_of_rest {r a b n : Nat} {v : Vec} (hr : 6≤r)
    (ha : H r≤a) (ab : a≤b) (bk : b≤K r) (lt : b<n)
    (gn : H r≤g n) (p : Path a v) (bias : v 1=2)
    (val : dot a (rest v n b)=50) (pos : ∀ j, b<j → j≤n → 0<rho v n j) :
    Wedge (g (b+1)-1) (H r) a (rest v n b) := by
  obtain ⟨low,_,_,_⟩ := two_tri hr
  obtain ⟨h,_,_,old,new⟩ := boundaries hr
  obtain ⟨u,y⟩ := triangle_front hr (by omega : H r≤b) bk
  let t := g (b+1)-1
  have ht : 10≤t ∧ t≤a ∧ t<g (b+1) := by unfold t; omega
  obtain ⟨path,first⟩ := rest_fixed (n:=n) (by omega : 3≤t) ht.2.2 (p.restrict ht.2.1)
  have rise (i : Nat) (l : t≤i) (k : i<a) (endp : i<g n) :
      rest v n b i-rest v n b (i+1)≤0 := by
    have d := (rest_change lt pos (by omega : i<b)).2.1 (by unfold t at l; omega) endp
    have := (p.step i (by omega) k).2
    omega
  refine ⟨path,by rw [first,bias],val,?_,fun i l k => rise i l (by omega) (by omega),?_⟩
  · intro i l k
    exact Int.le_trans (rest_change lt pos (by omega : i<b)).1 (p.step i l k).2
  · intro j l k d
    have inside : j<g n := by
      by_cases q : g n≤j
      · have e := (rest_change lt pos (by omega : j<b)).2.2 q
        have := (p.step j (by omega) k).1; omega
      omega
    have high : K r+2≤n := by
      by_cases z : n≤c (H r+1)
      · have := max_iff.mp z; omega
      omega
    have hard := drop_pair v (m:=n) (t:=b+1) (s:=H r) (p:=K r+2) (by omega)
      (by omega) high (by omega) new (by omega) (fun j u w => pos j u w)
    have step := (p.step (H r) (by omega) (by omega)).2
    exact ⟨by unfold rest; omega,fun i u w => rise i u (by omega) (by omega)⟩

#print axioms two_tri
#print axioms triangle_front
#print axioms wedge_of_rest
end CGGap
