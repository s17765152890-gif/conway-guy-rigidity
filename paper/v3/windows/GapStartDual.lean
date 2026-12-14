import GapLooseInterrupt
namespace CGGap
open BohmanWindow ConwayGuy DigitTransfer JungPersistence

/-- A prefix of a first-collision row, after reflection.
The index z is the prescribed count plus 3, not the length. -/
def Fork (r z : Nat) (t : Sign) : Prop :=
  Early.Admissible (K r) t ∧ dw t (K r)=retained z+weight (K r)-50 ∧
    dc t (K r)=(z:Int)-3

theorem start_dual {r : Nat} {f : Sign} (hr : 5≤r) :
    StartRow r f ↔ Fork r (H r+1) (fun i => -f i) := by
  obtain ⟨lo,eq,_⟩ := sizes hr
  have w := (weights hr).1
  have add := retained_succ (by omega : 3≤H r)
  have eq' := CDescent.slot_count (by omega : 3≤K r)
  unfold StartRow Fork dw dc startWeight
  rw [negate_moment,negate_moment]
  unfold weight at *
  constructor
  · rintro ⟨a,u,c⟩
    exact ⟨negate_adm a,by omega,by omega⟩
  · rintro ⟨a,u,c⟩
    exact ⟨by simpa only [Int.neg_neg] using negate_adm a,by omega,by omega⟩

theorem start_fork {m : Nat} {f : Sign} (hm : 2≤m) :
    HitRow m (N m) 1 f ↔
      Fork (m+3) (H (m+3)+1) (fun i => -f i) ∧
      f (JungEntry.K m)= -1 ∧ f (JungEntry.K m+1)= -1 ∧
      ∀ i, JungEntry.K m+2≤i → i<N m → f i=1 := by
  rw [start_rows hm,start_dual (by omega : 5≤m+3)]

#print axioms start_dual
#print axioms start_fork
end CGGap
