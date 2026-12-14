import GapWedgeStep
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

def WedgeLaw (r : Nat) : Prop :=
  ∀ {a n : Nat} {v : Vec}, H (r-1)≤a → a≤H r → H r≤n → n≤K r → g n≤a+1 →
    Wedge a (H r) n v → 0<v (H r) ∧ ∀ i, H r<i → i≤n → v i=0

theorem no_upper_end {r a n : Nat} {v : Vec} (hr : 7≤r) (ih : WedgeLaw (r-1))
    (la : H (r-1)≤a) (ah : a≤H r) (hn : H r<n) (gd : g n≤a+1)
    (s : Wedge a (H r) n v) (last : 0<v n) : False := by
  obtain ⟨low,_,_,_,_⟩ := boundaries (by omega : 6≤r-1)
  obtain ⟨_,_,bound,prev⟩ := two_tri (by omega : 6≤r)
  have h := tri_mono (by omega : 6≤r-1)
  change 21≤H r at h
  obtain ⟨b,ab,lt,gb,small,neg,pos⟩ := open_break s.path s.up (by omega) (by omega)
    s.goal (by omega) last
  have inc (i : Nat) (l : a≤i) (u : i<b) : v i-v (i+1)≤0 := by
    by_cases hb : H r<b
    · exact (s.link b hb lt small).2 i l u
    exact s.rise i l (by omega)
  obtain ⟨w,flat⟩ := flat_front (by omega) ab lt gd s.path s.bias s.val s.up inc neg pos
  have bk : b≤H r := by
    by_cases hb : H r<b
    · have d := (s.link b hb lt small).1
      have e := (rest_change lt pos hb).1
      rw [flat (H r) ah (by omega),flat (H r+1) (by omega) (by omega)] at e
      omega
    omega
  have gn : H (r-1)<g n := by
    by_cases m : g n≤H (r-1)
    · have := max_iff.mpr m; omega
    omega
  have wa := wedge_of_rest (by omega : 6≤r-1) la ab (by omega) lt (by omega)
    s.path s.bias w pos
  obtain ⟨left,right⟩ := triangle_front (by omega : 6≤r-1) (by omega : H (r-1)≤b) (by omega)
  have ga := mono (by omega : a≤b+1)
  obtain ⟨p,z⟩ := ih left right la (by omega) (by omega) wa
  by_cases e : H (r-1)=a
  · rw [e,flat a (Nat.le_refl _) ab] at p; omega
  have d := (rest_change lt pos (by omega : H (r-1)<b)).2.1 (by omega) gn
  have u := s.up (H (r-1)) (by omega) (by omega)
  have t := z (H (r-1)+1) (by omega) (by omega)
  omega

theorem wedge_law {r : Nat} (hr : 6≤r) : WedgeLaw r := by
  induction hr with
  | refl =>
    intro a n v l u h k g s
    exact Wedge.bottom l u h k g s
  | @step r hr ih =>
    change 6≤r at hr
    change WedgeLaw (r+1)
    intro a n v la ah hn hi gd s
    have h := (boundaries hr).1
    rw [Nat.add_sub_cancel] at la
    induction hn with
    | refl => exact ⟨s.left (by omega) ah gd,fun i l u => by omega⟩
    | @step n hn aux =>
      change H (r+1)≤n at hn
      change n+1≤K (r+1) at hi
      change g (n+1)≤a+1 at gd
      have e : v (n+1)=0 := by
        have neg := Int.not_lt.mp (no_minus (by omega : 15≤n+1)
          (by omega : 10≤a) s.path s.bias s.up s.val gd)
        have pos := Int.not_lt.mp (no_upper_end (by omega : 7≤r+1) ih la ah
          (by omega : H (r+1)<n+1) gd s)
        omega
      have := mono (show n≤n+1 by omega)
      obtain ⟨p,q⟩ := aux (by omega) (by omega) (s.pop e)
      refine ⟨p,?_⟩
      intro i l u
      by_cases z : i=n+1
      · rwa [z]
      exact q i l (by omega)

#print axioms no_upper_end
#print axioms wedge_law
end CGGap
