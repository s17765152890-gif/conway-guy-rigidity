import DigitTransfer
namespace CDescent
open DigitTransfer ConwayGuy

/-- Center the retained digits by subtracting one. -/
def Signed (n : Nat) (w b : Int) :=
  ∃ q t, Rep cgU n q t ∧ (q:Int)-mass cgU n=w ∧ (t:Int)-slots n=b

def F (n : Nat) := Signed n (-50) (-2)

/-- sign=1 means the highest nonzero signed coefficient is positive.
The residual digits are 1+c for sign=1 and 1-c for sign=-1. -/
def Top (j : Nat) (s : Int) :=
  ∃ q t, Rep cgU j q t ∧ (q:Int)=mass cgU j-(cgU j:Int)-50*s ∧
    (t:Int)=(j:Int)-3-2*s

theorem slot_count {n : Nat} (h : 3≤n) : slots n=n-2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n=2
    · subst n; decide
    rw [slots,if_neg (by omega),ih (by omega)]
    omega

theorem splitF {j : Nat} (h : 3≤j) :
    F (j+1) ↔ F j ∨ Top j 1 ∨ Top j (-1) := by
  have sm : mass cgU (j+1)=mass cgU j+cgU j := by rw [mass,if_neg (by omega)]
  have sj := slot_count h
  have sn := slot_count (by omega : 3≤j+1)
  constructor
  · rintro ⟨q,t,r,v,c⟩
    obtain ⟨a,b,d,pr,lim,eq,ct⟩ := peel r
    rcases (show d=0 ∨ d=1 ∨ d=2 by omega) with rfl|rfl|rfl
    · obtain ⟨x,y,rep,m,k⟩ := reflect pr
      rw [Nat.zero_mul] at eq
      exact Or.inr (Or.inr ⟨x,y,rep,by omega,by omega⟩)
    · rw [Nat.one_mul] at eq
      exact Or.inl ⟨a,b,pr,by omega,by omega⟩
    · rw [Nat.two_mul] at eq
      exact Or.inr (Or.inl ⟨a,b,pr,by omega,by omega⟩)
  · rintro (⟨a,b,r,e,f⟩|⟨a,b,r,e,f⟩|⟨a,b,r,e,f⟩)
    · refine ⟨_,_,Rep.step (d:=1) r (by decide) (by omega),?_,by omega⟩
      rw [Nat.one_mul]; omega
    · refine ⟨_,_,Rep.step (d:=2) r (by decide) (by omega),?_,by omega⟩
      rw [Nat.two_mul]; omega
    · obtain ⟨x,y,rep,m,k⟩ := reflect r
      exact ⟨x,y,pad rep (by omega),by omega,by omega⟩

theorem splitC {H : Nat} (h : 5≤H) (lo : 50≤mass cgU H)
    (hi : mass cgU H<2*cgU H) :
    Rep cgU (H+1) (mass cgU H-50) (H-4) ↔ F H ∨ Top H 1 := by
  have := slot_count (by omega : 3≤H)
  constructor
  · intro rep
    obtain ⟨a,b,d,r,lim,eq,cnt⟩ := peel rep
    rcases (show d=0 ∨ d=1 ∨ d=2 by omega) with rfl|rfl|rfl
    · rw [Nat.zero_mul] at eq
      exact Or.inl ⟨a,b,r,by omega,by omega⟩
    · rw [Nat.one_mul] at eq
      exact Or.inr ⟨a,b,r,by omega,by omega⟩
    · rw [Nat.two_mul] at eq; omega
  · rintro (⟨a,b,r,e,f⟩|⟨a,b,r,e,f⟩)
    · rw [show mass cgU H-50=a by omega,show H-4=b by omega]
      exact pad r (by omega)
    · have p := Rep.step (d:=1) r (by decide) (by omega)
      rw [Nat.one_mul] at p
      rwa [show mass cgU H-50=a+cgU H by omega,show H-4=b+1 by omega]

end CDescent
namespace CDescent
open DigitTransfer ConwayGuy

theorem jump {A B j q t : Nat} {s : Int}
    (ab : A≤B) (hb : 3≤B) (idx : j+A=2*B+2)
    (bal : mass cgU j+mass cgU A=2*mass cgU B+cgU j+cgU A)
    (cut : ∀ k, A≤k → (mass cgU A:Int)-cgU A+50*s<cgU k)
    (w : (q:Int)=mass cgU j-(cgU j:Int)-50*s)
    (c : (t:Int)=(j:Int)-3-2*s) :
    Rep cgU B q t ↔ Top A (-s) := by
  have := slot_count hb
  constructor
  · intro h
    obtain ⟨x,y,r,e,f⟩ := reflect h
    exact ⟨x,y,trim ab (fun k hk => by have := cut k hk; omega) r,by omega,by omega⟩
  · rintro ⟨x,y,r,e,f⟩
    obtain ⟨a,b,p,m,n⟩ := reflect (pad r ab)
    rwa [show q=a by omega,show t=b by omega]

def Residual (j i : Nat) (s : Int) :=
  ∃ a b, Rep cgU i a b ∧ (a:Int)+cgU (i+1)=mass cgU j-(cgU j:Int)-50*s ∧
    (b:Int)=(j:Int)-4-2*s

theorem descend {n i : Nat} {s : Int} (hi : 3≤i) (hn : i+2≤n)
    (ig : i=cgP (n+1))
    (cut : ∀ k, i+2≤k → (mass cgU (n+1):Int)-cgU (n+1)-50*s<cgU k)
    (lim : (mass cgU (n+1):Int)-cgU (n+1)-50*s<2*(cgU (i+1):Int))
    (h : Top (n+1) s) :
    Top n s ∨ Residual (n+1) i s ∨
    ∃ q t, Rep cgU i q t ∧ (q:Int)=mass cgU (n+1)-(cgU (n+1):Int)-50*s ∧
      (t:Int)=((n+1:Nat):Int)-3-(2*s:Int) := by
  obtain ⟨q,t,r,w,c⟩ := h
  have recu := cgU_rec_add (by omega : 2≤n+1)
  rw [Nat.add_sub_cancel,← ig] at recu
  have sm : mass cgU (n+1)=mass cgU n+cgU n := by rw [mass,if_neg (by omega)]
  obtain ⟨x,y,d,p,ld,e,f⟩ := peel (trim (show i+2≤n+1 by omega)
    (fun k hk => by have := cut k hk; omega) r)
  obtain ⟨a,b,z,g,lz,m,k⟩ := peel p
  by_cases zero : z=0
  · subst z
    rw [Nat.zero_mul] at m
    rcases (show d=0 ∨ d=1 ∨ d=2 by omega) with rfl|rfl|rfl
    · rw [Nat.zero_mul] at e
      exact Or.inr (Or.inr ⟨a,b,g,by omega,by omega⟩)
    · rw [Nat.one_mul] at e
      exact Or.inr (Or.inl ⟨a,b,g,by omega,by omega⟩)
    · rw [Nat.two_mul] at e; omega
  · have p' := Rep.step (d:=z-1) g (by omega) (by omega)
    have r' := Rep.step (d:=d) p' ld (by omega)
    have eq : z*cgU i=(z-1)*cgU i+cgU i := by
      conv => lhs; rw [← Nat.sub_add_cancel (show 1≤z by omega), Nat.add_mul, Nat.one_mul]
    exact Or.inl ⟨_,_,pad r' hn,by omega,by omega⟩

#print axioms splitC
#print axioms splitF
#print axioms jump
#print axioms descend
end CDescent
