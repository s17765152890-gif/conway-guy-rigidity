import GapPairTest
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

/-- Three targets. The first is the difference, the others are the two entries. -/
def Root (w z : Int) : Prop :=
  (w= -50 ∧ z= -2) ∨ (w= -24 ∧ z=0) ∨ (w= -26 ∧ z= -2)

def Anchor (w z : Int) : Prop := Root w z ∨ Root (-w) (-z)

theorem Anchor.flip {w z : Int} (a : Anchor w z) : Anchor (-w) (-z) := by
  unfold Anchor Root at *; omega

theorem Anchor.lim {w z : Int} (a : Anchor w z) : -50≤w ∧ w≤50 := by
  unfold Anchor Root at *; omega

theorem Root.up {w z : Int} (a : Root w z) : Anchor w z := Or.inl a

theorem frame_targets {a b c d e f g h i j k l m : Int}
    (goal : Anchor a (a-b-c))
    (a1 : UnitStep (a-2*b+d+e)) (a2 : b-2*c+f=0)
    (a3 : UnitStep (c-2*d+g+h))
    (a4 : UnitStep (d-2*e+i)) (a5 : UnitStep (e-2*f+j))
    (a6 : UnitStep (f-2*g+k+l)) (a7 : UnitStep (g-2*h+m))
    (a8 : h≤2*i) (a9 : i≤2*j) (a10 : j+1≤2*k) (a11 : k≤2*l) (a12 : l≤2*m) :
    False := by
  rcases goal with (⟨w,z⟩|⟨w,z⟩|⟨w,z⟩)|(⟨w,z⟩|⟨w,z⟩|⟨w,z⟩)
  · exact low_test (Or.inr w) ⟨by omega,by omega,-1,by omega⟩
      a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  · exact testn24 w z a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  · exact testn26 w z a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  · exact low_test (by omega : a=50 ∨ a= -50) ⟨by omega,by omega,1,by omega⟩
      a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  · exact testp24 (by omega : a=24) (by omega : a-b-c=0) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  · exact testp26 (by omega : a=26) (by omega : a-b-c=2) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12

theorem low_anchor {m h : Nat} {v : Vec} (hv : Path h v)
    (hm : 19≤m) (hh : 13≤h) (goal : Anchor (dot m v) (v 1))
    (pos : ∀ i, 14≤i → i≤m → 0<rho v m i) : False := by
  have low := hv.restrict hh
  obtain ⟨fr,first⟩ := frame hm (show Free 13 v from ⟨low.fixed,low.step⟩)
  rw [first,←first_rho v (show 1≤m by omega)] at goal
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12⟩ := fr
  refine frame_targets goal a1 a2 a3 a4 a5 a6 a7 ?_ ?_ ?_ ?_ ?_
  · have := pos 14 (by decide) (by omega); omega
  · have := pos 15 (by decide) (by omega); omega
  · have := pos 16 (by decide) (by omega); have := pos 17 (by decide) (by omega); omega
  · have := pos 18 (by decide) (by omega); omega
  · have := pos 19 (by decide) (by omega); omega

theorem anchor_small_end {n : Nat} {v : Vec} (hv : Path n v) (hn : 8≤n)
    (ht : Anchor (dot n v) (v 1)) : UnitStep (v n) := by
  have a := defect hv
  have b := defect hv.neg
  rw [negdot,Int.neg_mul] at b
  have recu := cgU_rec_add (by omega : 2≤n+1)
  rw [Nat.add_sub_cancel] at recu
  have m := margin hn
  have t := ht.lim
  constructor
  · apply Classical.byContradiction; intro h
    have := Int.mul_le_mul_of_nonneg_right (show v n≤ -2 by omega) (Int.ofNat_nonneg (cgU n))
    omega
  · apply Classical.byContradiction; intro h
    have := Int.mul_le_mul_of_nonneg_right (show 2≤v n by omega) (Int.ofNat_nonneg (cgU n))
    omega

set_option maxHeartbeats 3000000 in
theorem core_short {w b : Int} (hb : Root w b) :
    shortTest 19 (retained 19+w) (17+b)=false := by
  rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem anchor_short {n : Nat} {v : Vec} (lo : 8≤n) (hi : n<19) (hv : Path n v)
    (ht : Anchor (dot n v) (v 1)) : False := by
  have last := anchor_small_end hv lo ht
  let y : Vec := fun j => if j≤n then v j else 0
  have same (j : Nat) (h : j≤n) : y j=v j := by simp [y,h]
  have py : Path 19 y := by
    refine ⟨by rw [same 1 (by omega)]; exact hv.bias,?_,?_⟩
    · rw [same 2 (by omega),same 3 (by omega),hv.fixed]
    · intro i l _
      by_cases h : i<n
      · rw [same i (by omega),same (i+1) h]; exact hv.step i l h
      by_cases e : i=n
      · subst i; simpa [y,show ¬n+1≤n by omega] using last
      simp [y,show ¬i≤n by omega,show ¬i+1≤n by omega,UnitStep]
  have eq : dot 19 y=dot n v := by
    unfold dot
    have te : total (fun j => y j * d j) 19 =
        total (fun j => if j≤n then v j * d j else 0) 19 := by
      apply total_congr
      intro j _ _
      by_cases h : j≤n <;> simp [y,h]
    rw [te,cut,Nat.min_eq_right (by omega)]
  have tz : y 19=0 := by simp [y,show ¬19≤n by omega]
  have no (f : Vec) (hf : Path 19 f) (zero : f 19=0) (g : Root (dot 19 f) (f 1)) : False := by
    have z := inverse_encode (by decide : 3≤19) (show Free 19 f from ⟨hf.fixed,hf.step⟩)
    rw [zero,Int.zero_mul,Int.sub_zero,Int.sub_zero] at z
    have c := shortTest_complete z
    change shortTest 19 (retained 19+dot 19 f) (17+f 1)=true at c
    rw [core_short g] at c
    contradiction
  rw [←eq,←same 1 (by omega)] at ht
  rcases ht with a|b
  · exact no _ py tz a
  · exact no _ py.neg (by simp [tz]) (by rw [negdot]; exact b)

#print axioms frame_targets
#print axioms low_anchor
#print axioms core_short
#print axioms anchor_short
end CGGap
