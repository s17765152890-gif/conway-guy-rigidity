import GapElim
import CDescent
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy DigitTransfer CDescent

/-- Each digit at i adds (digit-1) to heights 1..i. Omitted positions add zero. -/
def raise (v : Vec) (i : Nat) (x : Int) : Vec :=
  fun k => v k + x * (if k≤i then 1 else 0)

theorem raise_dot (v : Vec) {i m : Nat} (h : i≤m) (x : Int) :
    dot m (raise v i x) = dot m v + x * (cgU i:Int) := by
  have e : dot m (raise v i x) = total (fun k => v k*d k + x*(if k≤i then d k else 0)) m := by
    apply total_congr; intro j _ _
    by_cases e : j≤i <;> simp [raise,e,Int.add_mul]
  rw [e,total_lin,cut,Nat.min_eq_right h,d_prefix]; rfl

theorem encode {n q t : Nat} (r : Rep cgU n q t) (m : Nat) (hm : n≤m) :
    ∃ v : Vec, v 1=(t:Int)-slots n ∧ v 2=v 3 ∧
      (∀ i, 1≤i → i<m → UnitStep (v i-v (i+1))) ∧
      (∀ i, n≤i → v i=0) ∧ dot m v=(q:Int)-DigitTransfer.mass cgU n := by
  induction r with
  | nil =>
    refine ⟨fun _ => 0,by simp [slots],rfl,fun _ _ _ => by simp [UnitStep],fun _ _ => rfl,?_⟩
    have zero (j : Nat) : dot j (fun _ => 0)=0 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [dot_step,ih,Int.zero_mul,Int.add_zero]
    simp [zero,DigitTransfer.mass]
  | @step i a b z r lim skip ih =>
    obtain ⟨v,bias,pin,st,tail,wt⟩ := ih (by omega)
    by_cases absent : i=0 ∨ i=2
    · refine ⟨v,by simp [skip absent,slots,absent,bias],pin,st,fun k h => tail k (by omega),?_⟩
      simp [skip absent,DigitTransfer.mass,absent,wt]
    let x : Int := (z:Int)-1
    refine ⟨raise v i x,?_,?_,?_,?_,?_⟩
    · simp [raise,show 1≤i by omega,slots,absent,bias,x]; omega
    · by_cases lo : i<2
      · simp [raise,pin,show ¬2≤i by omega,show ¬3≤i by omega]
      · simp [raise,pin,show 2≤i by omega,show 3≤i by omega]
    · intro k hk h
      rcases Nat.lt_trichotomy k i with lt|eq|gt
      · have p := st k hk h
        simp only [raise,if_pos (show k≤i by omega),if_pos (show k+1≤i by omega)]
        unfold UnitStep at *; omega
      · subst k
        simp [raise,show ¬i+1≤i by omega,tail i (by omega),tail (i+1) (by omega),UnitStep,x]
        omega
      · simp [raise,show ¬k≤i by omega,show ¬k+1≤i by omega,tail k (by omega),
          tail (k+1) (by omega),UnitStep]
    · intro k h
      simp [raise,show ¬k≤i by omega,tail k (by omega)]
    · rw [raise_dot v (by omega : i≤m),wt,DigitTransfer.mass,if_neg absent]
      unfold x
      rw [Int.sub_mul,Int.one_mul,Int.natCast_add,Int.natCast_mul,Int.natCast_add]
      omega

/-- Uniform exclusion of the two target weights at all five even biases. -/
theorem signed_gap {n : Nat} {w b : Int} (hw : w=50 ∨ w= -50) (hb : Band b) :
    ¬Signed n w b := by
  rintro ⟨q,t,r,eq,count⟩
  obtain ⟨v,bias,pin,st,_,wt⟩ := encode r (n+8) (by omega)
  exact path_gap _ v (by omega : 8≤n+8) ⟨by rwa [bias,count],pin,st⟩ (by rwa [wt,eq])

theorem F_absent (n : Nat) : ¬F n :=
  signed_gap (Or.inr rfl) ⟨by decide,by decide,-1,by decide⟩

/-- All five even biases at the high positive digit. Negative signs are reflected. -/
theorem top_gap {j q t : Nat} {s : Int} (hj : 3≤j) (hs : s=1 ∨ s= -1)
    (hw : (q:Int)=DigitTransfer.mass cgU j-(cgU j:Int)-50*s)
    (hb : Band ((t:Int)-((j:Int)-3))) : ¬Rep cgU j q t := by
  intro r
  have z := Rep.step (d:=2) r (by decide) (by omega)
  apply signed_gap (n:=j+1) (w:= -50*s) (by omega) hb
  refine ⟨_,_,z,?_,?_⟩
  · rw [DigitTransfer.mass,if_neg (by omega : ¬(j=0 ∨ j=2))]
    omega
  · rw [slot_count (by omega : 3≤j+1)]
    omega

/-- The five central counts are impossible for the second branch of descend,
    even when i is not the guide index. -/
theorem five_count_gap {i j q t : Nat} {s : Int} (hi : 3≤i) (lt : i+2≤j)
    (hs : s=1 ∨ s= -1)
    (hw : (q:Int)+cgU (i+1)=DigitTransfer.mass cgU j-(cgU j:Int)-50*s)
    (hb : Band ((t:Int)-((j:Int)-4))) : ¬Rep cgU i q t := by
  intro r
  have z := Rep.step (d:=1) (pad r (Nat.le_succ i)) (by decide) (by omega)
  rw [Nat.one_mul] at z
  exact top_gap (by omega : 3≤j) hs (by rw [Int.natCast_add]; exact hw)
    (by rwa [show ((t+1:Nat):Int)-((j:Int)-3)=(t:Int)-((j:Int)-4) by omega]) (pad z lt)

theorem residual_absent {i j : Nat} {s : Int} (hi : 3≤i) (lt : i+2≤j)
    (hs : s=1 ∨ s= -1) : ¬Residual j i s := by
  rintro ⟨q,t,r,w,b⟩
  exact five_count_gap hi lt hs w ⟨by omega,by omega,-s,by omega⟩ r

theorem mass_full {n : Nat} (h : 3≤n) :
    (DigitTransfer.mass cgU n:Int)+2=P n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases z : k=2
    · subst k; decide
    have prev := ih (by omega)
    rw [DigitTransfer.mass,if_neg (by omega : ¬(k=0 ∨ k=2)),P,Int.natCast_add]; omega

/-- Exact C branch from TransferNotes, with every H≥8. -/
theorem C_absent {H : Nat} (h : 8≤H) :
    ¬Rep cgU (H+1) (DigitTransfer.mass cgU H-50) (H-4) := by
  have low : 50≤DigitTransfer.mass cgU H := by
    induction h with
    | refl => decide
    | @step k hk ih => rw [DigitTransfer.mass]; omega
  have high : DigitTransfer.mass cgU H<2*cgU H := by
    have mp := mass_full (by omega : 3≤H)
    have m := margin h
    have u := cgU_rec_add (by omega : 2≤H+1)
    rw [Nat.add_sub_cancel] at u
    omega
  rw [splitC (by omega) low high]
  rintro (f|⟨q,t,r,e,f⟩)
  · exact F_absent H f
  · exact top_gap (by omega) (Or.inl rfl) e ⟨by omega,by omega,-1,by omega⟩ r

#print axioms signed_gap
#print axioms F_absent
#print axioms top_gap
#print axioms five_count_gap
#print axioms residual_absent
#print axioms C_absent
end CGGap
