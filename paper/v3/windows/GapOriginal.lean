import GapSigned

namespace CGGap
open BohmanWindow ConwayGuy DigitTransfer JungPersistence

/-- Same orientation as GapRollback.Gap. For the row sum +target, negate f. -/
def GapAt (m n : Nat) (b : Int) : Prop :=
  ∃ f : Sign, GapRollback.Gap n (GapRollback.target m) f ∧ moment f unitWeight n=b

theorem negate_moment (f w : Sign) (n : Nat) :
    moment (fun i => -f i) w n= -moment f w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [moment,moment,ih,Int.neg_mul]; omega

theorem negate_adm {n : Nat} {f : Sign} (a : Early.Admissible n f) :
    Early.Admissible n (fun i => -f i) := by
  obtain ⟨bounds,h0,h2⟩ := a
  exact ⟨fun i hi => by have := bounds i hi; change -1≤ -f i ∧ -f i≤1; omega,by simp [h0],by simp [h2]⟩

theorem gap_at_digits (m n : Nat) (b : Int) :
    GapAt m n b ↔
    Z n (retained n + (-(b*weight n)-GapRollback.target m)) ((slots n:Int)+(-b)) := by
  rw [digits_iff]
  constructor
  · rintro ⟨f,⟨a,v⟩,e⟩
    rw [GapRollback.expand,e] at v
    exact ⟨_,negate_adm a,by rw [negate_moment]; omega,by rw [negate_moment,e]⟩
  · rintro ⟨f,a,v,e⟩
    refine ⟨_,⟨negate_adm a,?_⟩,by rw [negate_moment,e]; omega⟩
    rw [GapRollback.expand,negate_moment,negate_moment,e,v,Int.neg_neg]
    omega

theorem index_k (m : Nat) : JungEntry.K m=K (m+3) := rfl
theorem index_l (m : Nat) : JungEntry.K (m+1)=L (m+3) := rfl
theorem index_n {m : Nat} (hm : 3≤m) : N m=L (m+3)+4 := by
  rw [N,if_neg (by omega : m≠1),index_l]

theorem gap_one_digits {m n : Nat} (hn : 3≤n) :
    GapAt m n 1 ↔ Z n (Q n (offset (m+3))) ((n:Int)-3) := by
  have h0 := mass_full hn
  have h1 := CDescent.slot_count hn
  have h2 := cgU_mono (JungEntry.base m)
  have h3 : cgU 6=24 := by decide
  rw [index_k] at h2
  rw [gap_at_digits,Q,prefix_eq,GapRollback.target,index_k,Int.one_mul]
  unfold offset weight retained
  constructor <;> intro h <;> apply h.change <;> omega

theorem gap_one_late {m : Nat} (hm : 3≤m) (s : Nat) :
    GapAt m (L (m+3)+s) 1 ↔ Late (m+3) s := by
  have ⟨_,_,_⟩ := sizes (show 5≤m+3 by omega)
  rw [gap_one_digits (by omega),Late,deficit,Int.natCast_add]

theorem early_negative {r n : Nat} (hr : 6≤r) (hn : 1≤n) (up : n≤L r) :
    Q n (offset r)<0 := by
  have ⟨h,k,l⟩ := sizes (by omega : 5≤r)
  have neg : Q (L r) (offset r)<0 := by
    have init := (late_id hr).1
    have bound := (late_limits hr).2.1
    have dbl := tri_double (show 2≤r+1 by omega)
    rw [Nat.add_sub_cancel] at dbl
    change (cgU (L r+1):Int)+cgU (K r)=2*cgU (L r) at dbl
    unfold deficit Q at init
    rw [prefixSum,Int.natCast_add] at init
    unfold Q; omega
  have mono {j : Nat} (le : n≤j) : Q n (offset r)≤Q j (offset r) := by
    induction le with
    | refl => omega
    | @step j le ih =>
      have hi : 1≤j := Nat.le_trans hn le
      rw [DigitTransfer.increment j (offset r) hi]
      omega
  have := mono up; omega

/-- Sharp onset of the specified bias. No pivot or tail is assumed. -/
theorem gap_one_iff {m n : Nat} (hm : 3≤m) (hn : 3≤n) :
    GapAt m n 1 ↔ N m≤n := by
  constructor
  · intro h
    by_cases low : n≤L (m+3)
    · have neg := early_negative (show 6≤m+3 by omega) (by omega) low
      obtain ⟨q,t,_,w,_⟩ := (gap_one_digits hn).mp h
      omega
    rw [index_n hm]
    apply Classical.byContradiction
    intro e
    have eq : L (m+3)+(n-L (m+3))=n := by omega
    apply late_three_absent (show 6≤m+3 by omega)
      (show 1≤n-L (m+3) by omega) (by omega)
    apply (gap_one_late hm _).mp
    rwa [eq]
  · intro le
    obtain ⟨f,hf⟩ := all_starts m (by omega)
    obtain ⟨u,hu⟩ := high hf le
    refine ⟨u,⟨⟨hu.range,hu.omit0,hu.omit2⟩,?_⟩,hu.bias⟩
    rw [GapRollback.expand,hu.bias,Int.one_mul,GapRollback.target]
    have := hu.value
    omega

theorem minus_one_iff {m n : Nat} (hm : 3≤m) (hn : 3≤n) :
    (∃ f : Sign, Early.Admissible n f ∧ Early.val n f n=GapRollback.target m ∧
      moment f unitWeight n= -1) ↔ N m≤n := by
  rw [←gap_one_iff hm hn]
  constructor
  · rintro ⟨f,a,v,e⟩
    rw [GapRollback.expand] at v
    refine ⟨_,⟨negate_adm a,?_⟩,by rw [negate_moment,e]; decide⟩
    rw [GapRollback.expand,negate_moment,negate_moment,Int.neg_mul]
    omega
  · rintro ⟨f,⟨a,v⟩,e⟩
    rw [GapRollback.expand] at v
    refine ⟨_,negate_adm a,?_,by rw [negate_moment,e]⟩
    rw [GapRollback.expand,negate_moment,negate_moment,Int.neg_mul]
    omega

#print axioms gap_at_digits
#print axioms gap_one_digits
#print axioms gap_one_late
#print axioms early_negative
#print axioms gap_one_iff
#print axioms minus_one_iff
end CGGap
