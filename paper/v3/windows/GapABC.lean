import GapOneLayer
namespace CGGap
open BohmanWindow ConwayGuy DigitTransfer

/-- Triangle parameters of TransferNotes, with r≥9 in the application. -/
def H (r : Nat) := T (r-1)
def K (r : Nat) := T r
def L (r : Nat) := T (r+1)
def X (r : Nat) := triangleMass (r-2)+49
def retained (n : Nat) : Int := mass cgU n

def AWeight (r : Nat) := retained (H r)+cgU (H r)+2*X r-50
def BWeight (r : Nat) := retained (K r)+cgU (H r)+X r
def DWeight (r : Nat) := retained (K r)+X r

theorem sizes {r : Nat} (hr : 5≤r) :
    10≤H r ∧ K r=H r+r ∧ L r=K r+r+1 := by
  have a := tri_step (r-1)
  rw [Nat.sub_add_cancel (by omega : 1≤r)] at a
  have b := tri_mono (by omega : 4≤r-1)
  change 10≤T (r-1) at b
  unfold H K L
  have := tri_step r
  omega

theorem weights {r : Nat} (hr : 5≤r) :
    retained (K r)=cgU (K r)+retained (H r)+X r-50 ∧
    AWeight r+cgU (K r)=BWeight r ∧ BWeight r=E (L r)+50 ∧
    DWeight r+cgU (H r)=BWeight r := by
  obtain ⟨h,k,l⟩ := sizes hr
  have x := triE (by omega : 2≤r-1)
  rw [Nat.sub_add_cancel (by omega : 1≤r),show r-1-1=r-2 by omega] at x
  have y := triE (by omega : 2≤r)
  have z : triangleMass (r-1)=triangleMass (r-2)+cgU (T (r-1)) := by
    have t := triangleMass.eq_2 (r-2)
    rw [show (r-2).succ=r-1 by omega,show r-2+1=r-1 by omega] at t
    exact t
  have a := mass_full (by omega : 3≤H r)
  have b := mass_full (by omega : 3≤K r)
  unfold AWeight BWeight DWeight retained X H K L
  unfold H at a
  unfold K at b
  unfold E at x
  omega

/-- The ±50 gap directly excludes B even with the larger domain [0,L). -/
theorem B_long {r : Nat} (hr : 5≤r) :
    ¬Z (L r) (BWeight r) ((L r:Int)-1) := by
  rintro ⟨q,t,hit,e,count⟩
  obtain ⟨h,k,l⟩ := sizes hr
  obtain ⟨_,_,eq,_⟩ := weights hr
  unfold E at eq
  exact top_gap (by omega : 3≤L r) (Or.inr rfl) (by omega)
    ⟨by omega,by omega,1,by omega⟩ hit

theorem B_absent {r : Nat} (hr : 5≤r) :
    ¬Z (K r) (BWeight r) ((L r:Int)-1) := by
  intro h
  have := sizes hr
  exact B_long hr (h.pad (by omega))

theorem A_absent {r : Nat} (hr : 5≤r) :
    ¬Z (H r+2) (AWeight r) ((L r:Int)-2) := by
  intro h
  obtain ⟨a,k,l⟩ := sizes hr
  have bd := (weights hr).2.1
  have p := (h.pad (by omega : H r+2≤K r)).add (by omega) 1 (by decide)
  apply B_long hr
  apply Z.change (p.pad (by omega : K r+1≤L r)) <;> omega

theorem C_late {r : Nat} (hr : 5≤r) :
    ¬Z (K r) (retained (H r)-50) ((H r:Int)-4) := by
  rintro ⟨q,t,hit,e,count⟩
  obtain ⟨h,_,_⟩ := sizes hr
  apply C_untrimmed (K:=K r) (by omega : 8≤H r)
  unfold retained at e
  rwa [show mass cgU (H r)-50=q by omega,show H r-4=t by omega]

#print axioms weights
#print axioms B_long
#print axioms A_absent
#print axioms B_absent
#print axioms C_late
end CGGap
