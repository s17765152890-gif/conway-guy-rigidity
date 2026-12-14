import GapRow
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy DigitTransfer

/-- Recover the digits below n directly from the adjacent path differences. -/
theorem inverse_encode {n : Nat} {v : Vec} (hn : 3≤n) (hv : Free n v) :
    Z n ((DigitTransfer.mass cgU n:Int)+dot n v-v n*(cgU n:Int))
      ((n:Int)-2+v 1-v n) := by
  induction hn with
  | refl =>
    have pin := hv.fixed
    have ⟨a,b⟩ := hv.step 1 (by decide) (by decide)
    change -1≤v 1-v 2 at a
    change v 1-v 2≤1 at b
    change Z 3 ((1:Int)+(0+v 1*1+v 2*1+v 3*2)-v 3*4) ((3:Int)-2+v 1-v 3)
    have r : Rep cgU 1 0 0 := pad Rep.nil (by decide)
    let x : Nat := (v 1-v 2+1).toNat
    have y : (x:Int)=v 1-v 2+1 := by unfold x; omega
    have z := Rep.step (d:=x) r (by omega) (by omega)
    refine ⟨_,_,pad z (by decide : 2≤3),?_,?_⟩
    · rw [cgU_one,Nat.mul_one]; omega
    · omega
  | @step n h ih =>
    change 3≤n at h
    have ⟨a,b⟩ := hv.step n (by omega) (by omega)
    let x : Nat := (v n-v (n+1)+1).toNat
    have y : (x:Int)=v n-v (n+1)+1 := by unfold x; omega
    have z := (ih (hv.restrict (by omega))).add h x (by omega)
    change Z (n+1) ((DigitTransfer.mass cgU (n+1):Int)+dot (n+1) v-
      v (n+1)*(cgU (n+1):Int)) (((n+1:Nat):Int)-2+v 1-v (n+1))
    rw [dot_step,d,Nat.add_sub_cancel,DigitTransfer.mass,if_neg (by omega : ¬(n=0 ∨ n=2)),
      Int.natCast_add,Int.mul_sub]
    rw [y,Int.add_mul,Int.sub_mul,Int.one_mul] at z
    apply Z.change z <;> omega

theorem small_mirror {s δ : Int} (hs : s=1 ∨ s= -1) (hd : 6≤δ) :
    ¬Mirror 4 s δ := by
  rintro ⟨q,t,h,w,cnt⟩
  change (q:Int)=29+50*s at w
  change (t:Int)=10-3-δ at cnt
  change Rep cgU 10 q t at h
  have a : q=79 ∧ t≤1 := by omega
  obtain ⟨x,y,z,r,_,e,f⟩ := peel h
  change q=x+z*161 at e
  have zz : z=0 := by omega
  subst z
  obtain ⟨x',y',z',r',_,e',f'⟩ := peel r
  change x=x'+z'*84 at e'
  have z0 : z'=0 := by omega
  subst z'
  have cap {n b c : Nat} (u : Rep cgU n b c) (hn : n≤8) : b≤c*44 := by
    induction u with
    | nil => decide
    | @step i b c z prev _ _ ih =>
      have low := ih (by omega)
      have big := cgU_mono (by omega : i≤7)
      change cgU i≤44 at big
      have := Nat.mul_le_mul_left z big
      omega
  have := cap r' (by decide)
  omega

theorem high_cut {m : Nat} {v : Vec} {s δ : Int} (hv : Free m v)
    (hm : 19≤m) (last : 0<v m) (hs : s=1 ∨ s= -1) (hd : 6≤δ) (bias : v 1=δ)
    (weight : dot m v= -50*s) :
    ∃ p, 5≤p ∧ T (p+1)+1≤g m ∧ Mirror p s δ ∧
      (∀ j, T (p+1)≤j → j≤m → 0≤rho v m j) ∧
      (∀ j, T (p+1)<j → j≤T (p+1+1) → rho v m j=1) := by
  have goal : dot m v=50 ∨ dot m v= -50 := by omega
  have bad : ∃ i, 14≤i ∧ i≤m ∧ rho v m i≤0 := by
    apply Classical.byContradiction; intro no
    apply upper_pos_excluded hm hv (by omega) goal
    intro j l u
    by_cases a : 0<rho v m j
    · exact a
    · exact False.elim (no ⟨j,l,u,by omega⟩)
  obtain ⟨i,lo,hi,neg⟩ := bad
  obtain ⟨k,l,u,bk,pos⟩ := last_bad (rho v m) hi neg
  have kg : k<g m := by
    by_cases e : g m≤k
    · have := free_pos v hv last (by omega) u e; omega
    · omega
  obtain ⟨p,pl,eq,ne,wt,same⟩ := cut_shape hv (by omega : 15≤k+1) kg bk pos goal
  have pp := tri_lower (by omega : 2≤p)
  have a := tri_step p
  have e : k=T (p+1) := by omega
  subst k
  have mir : Mirror p s δ := by
    have r := (inverse_encode pp (hv.restrict (by omega))).reflect pp
    rw [ne,Int.neg_one_mul] at r
    unfold Mirror E
    apply Z.change r <;> omega
  have p5 : 5≤p := by
    by_cases h : p=4
    · subst p; exact False.elim (small_mirror hs hd mir)
    · omega
  have edge : rho v m (T (p+1))=0 := by
    unfold rho
    rw [←same (T (p+1)) (by omega) u,Int.sub_self]
  refine ⟨p,p5,kg,mir,?_,cut_row hv pl kg ne pos same⟩
  intro j lo hi
  by_cases h : T (p+1)=j
  · rw [←h,edge]; omega
  · have := pos j (by omega) hi; omega

#print axioms inverse_encode
#print axioms high_cut
end CGGap
