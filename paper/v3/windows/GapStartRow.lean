import GapLeadDigits
namespace CGGap
open BohmanWindow ConwayGuy DigitTransfer JungPersistence

/-- Every coefficient row at the first collision, covering m≥2. -/
def StartRow (r : Nat) (f : Sign) : Prop :=
  Early.Admissible (K r) f ∧ dw f (K r)=startWeight r ∧
  dc f (K r)=(K r:Int)+r-2

theorem start_dimensions {m : Nat} (hm : 2≤m) : N m=L (m+3)+4 := by
  rw [N,if_neg (by omega : m≠1),index_l]

theorem lead_inherit {m : Nat} {f : Sign} (hm : 2≤m)
    (a : Early.Admissible (N m) f) (w : dw f (N m)=fullWeight (m+3))
    (c : dc f (N m)=(N m:Int)-3) :
    (∀ i, K (m+3)+2≤i → i<N m → f i=1) ∧
      dw f (K (m+3)+2)=fullWeight (m+3) ∧ dc f (K (m+3)+2)=(N m:Int)-3 := by
  let r := m+3
  have hr : 5≤r := by unfold r; omega
  have en : N m=L r+4 := start_dimensions hm
  change dw f (N m)=fullWeight r at w
  obtain ⟨lo,k,l⟩ := sizes hr
  obtain ⟨q,top,cap,_,_⟩ := lead_limits hr
  have low : 3≤K r+2 := by omega
  obtain ⟨u,x,y⟩ := high_zero a (by omega : 3≤K r+3) (by omega) (by omega)
  have st := dw_inc f low
  have bound := a.1 (K r+2) (by omega)
  have nonneg := (dw_bounds (adm_cut a (by omega : K r+2≤N m))).1
  have last : f (K r+2)=1 := by
    by_cases z : f (K r+2)= -1
    · rw [z,show (1:Int)- -1=2 by decide] at st
      change dw f (K r+3)=_ ∧ dc f (K r+3)=_ at st; omega
    by_cases mid : f (K r+2)=0
    · rw [mid,Int.sub_zero,Int.one_mul] at st
      change dw f (K r+3)=_ ∧ dc f (K r+3)=_ at st
      have g : p (L r+3)=K r+2 := guide_block r 2 (by omega)
      have plus := increment_E (show 3≤L r+3 by omega)
      rw [g] at plus
      change E (L r+4)=_ at plus
      have old := digits_of (adm_cut a (by omega : K r+2≤N m))
      have hit : GapAt m (L r+3) 1 := by
        apply (two_sign_digits (by omega : 3≤L r+3)).1.mpr
        apply Z.change (old.pad (by omega : K r+2≤L r+3))
        · change dw f (K r+2)=E (L r+3)-(2*weight (K r)-50)
          unfold weight at *; omega
        · omega
      have := hit.late (by omega) (show K r≤L r+3 by omega)
      omega
    omega
  rw [last,Int.sub_self,Int.zero_mul] at st
  change dw f (K r+3)=_ ∧ dc f (K r+3)=_ at st
  change (∀ i, K r+2≤i → i<N m → f i=1) ∧ dw f (K r+2)=fullWeight r ∧ _
  refine ⟨?_,by omega,?_⟩
  · intro i li hi
    by_cases e : i=K r+2
    · rwa [e]
    exact u i (by omega) hi
  · change dc f (K r+2)=(N m:Int)-3
    omega

theorem lead_two {r : Nat} {f : Sign} (hr : 5≤r) (a : Early.Admissible (K r+2) f)
    (w : dw f (K r+2)=fullWeight r) (c : dc f (K r+2)=((L r:Int)+1)) :
    StartRow r f ∧ f (K r)= -1 ∧ f (K r+1)= -1 := by
  obtain ⟨lo,k,l⟩ := sizes hr
  obtain ⟨_,_,_,left,right⟩ := lead_limits hr
  have u := adm_cut a (by omega : K r+1≤K r+2)
  have v := adm_cut a (by omega : K r≤K r+2)
  have b := dw_inc f (by omega : 3≤K r+1)
  change dw f (K r+2)=_ ∧ dc f (K r+2)=_ at b
  have z := dw_inc f (by omega : 3≤K r)
  have hi := (dw_bounds u).2
  have hi' := (dw_bounds v).2
  have last : f (K r+1)= -1 := by
    have lim := a.1 (K r+1) (by omega)
    by_cases e : f (K r+1)= -1
    · exact e
    have := Int.mul_le_mul_of_nonneg_right (by omega : 1-f (K r+1)≤1)
      (show 0≤weight (K r+1) from Int.ofNat_nonneg _)
    rw [Int.one_mul] at this; omega
  rw [last,show (1:Int)- -1=2 by decide] at b
  unfold fullWeight at w
  have first : f (K r)= -1 := by
    have lim := a.1 (K r) (by omega)
    by_cases e : f (K r)= -1
    · exact e
    by_cases e0 : f (K r)=1
    · rw [e0,Int.sub_self,Int.zero_mul] at z; omega
    have mid : f (K r)=0 := by omega
    rw [mid,Int.sub_zero,Int.one_mul] at z
    have id := (weights hr).1
    have inc := retained_succ (by omega : 3≤H r)
    obtain ⟨q,t,rep,eq,cnt⟩ := (digits_of v).reflect (by omega)
    apply False.elim
    apply C_untrimmed (H:=H r+1) (K:=K r) (by omega)
    unfold startWeight retained weight at *
    rwa [show mass cgU (H r+1)-50=q by omega,show H r+1-4=t by omega]
  rw [first,show (1:Int)- -1=2 by decide] at z
  exact ⟨⟨v,by omega,by omega⟩,first,last⟩

theorem start_rows {m : Nat} {f : Sign} (hm : 2≤m) :
    HitRow m (N m) 1 f ↔
    StartRow (m+3) f ∧ f (JungEntry.K m)= -1 ∧ f (JungEntry.K m+1)= -1 ∧
    ∀ i, JungEntry.K m+2≤i → i<N m → f i=1 := by
  let r := m+3
  have hr : 5≤r := by unfold r; omega
  have en : N m=L r+4 := start_dimensions hm
  have val := (lead_limits hr).1
  obtain ⟨lo,k,l⟩ := sizes hr
  have cnt := CDescent.slot_count (show 3≤N m by omega)
  have eq : GapRollback.target m=2*weight (K r)-50 := rfl
  rw [hitRow_iff,Int.one_mul]
  change _ ↔ StartRow r f ∧ f (K r)= -1 ∧ f (K r+1)= -1 ∧ ∀ i, K r+2≤i → i<N m → f i=1
  constructor
  · rintro ⟨a,c,w⟩
    have full : dw f (N m)=fullWeight r := by
      rw [dw,w,eq,en]; unfold E retained weight at *; omega
    have total : dc f (N m)=(N m:Int)-3 := by unfold dc; omega
    obtain ⟨tail,x,y⟩ := lead_inherit hm a full total
    change dw f (K r+2)=fullWeight r at x
    change dc f (K r+2)=(N m:Int)-3 at y
    obtain ⟨s,d,e⟩ := lead_two hr (adm_cut a (by omega : K r+2≤N m)) x (by omega)
    exact ⟨s,d,e,tail⟩
  · rintro ⟨⟨a,w,c⟩,first,last,tail⟩
    have u := dw_inc f (show 3≤K r by omega)
    have v := dw_inc f (show 3≤K r+1 by omega)
    rw [first,show (1:Int)- -1=2 by decide] at u
    rw [last,show (1:Int)- -1=2 by decide] at v
    change dw f (K r+2)=_ ∧ dc f (K r+2)=_ at v
    have p := high_ones (by omega : 3≤K r+2) (by omega : K r+2≤N m) tail
    have full : dw f (N m)=fullWeight r := by unfold fullWeight; omega
    have total : dc f (N m)=(N m:Int)-3 := by omega
    refine ⟨⟨?_,a.2⟩,?_,?_⟩
    · intro i hi
      by_cases e : i<K r
      · exact a.1 _ e
      by_cases q : i=K r
      · rw [q,first]; decide
      by_cases t : i=K r+1
      · rw [t,last]; decide
      rw [tail i (by omega) hi]; decide
    · unfold dc at total; omega
    · rw [eq,en]; rw [en] at full
      unfold E dw retained weight at *; omega

#print axioms start_dimensions
#print axioms lead_inherit
#print axioms lead_two
#print axioms start_rows
end CGGap
