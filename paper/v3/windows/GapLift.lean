import GapTriangle
namespace CGGap
open BohmanWindow ConwayGuy DigitTransfer

/-- Representation with integer-valued targets (so subtraction is exact). -/
def Z (n : Nat) (q t : Int) : Prop :=
  ∃ a b, Rep cgU n a b ∧ (a:Int)=q ∧ (b:Int)=t

theorem Z.change {n : Nat} {q t q' t' : Int} (h : Z n q t) (hw : q=q') (hc : t=t') : Z n q' t' := by
  rwa [←hw,←hc]

theorem Z.pad {n m : Nat} {q t : Int} (h : Z n q t) (hm : n≤m) : Z m q t := by
  obtain ⟨a,b,r,e,f⟩ := h
  exact ⟨a,b,DigitTransfer.pad r hm,e,f⟩

theorem Z.add {n : Nat} {q t : Int} (h : Z n q t) (hn : 3≤n) (z : Nat) (hz : z≤2) :
    Z (n+1) (q+(z:Int)*cgU n) (t+z) := by
  obtain ⟨a,b,r,rfl,rfl⟩ := h
  exact ⟨_,_,Rep.step (d:=z) r hz (by omega),by rw [Int.natCast_add,Int.natCast_mul],
    by rw [Int.natCast_add]⟩

theorem Z.ones {n m : Nat} {q t : Int} (h : Z n q t) (hn : 3≤n) (hm : n≤m) :
    Z m (q+P m-P n) (t+m-n) := by
  induction hm with
  | refl => simpa using h
  | @step m le ih =>
    change n≤m at le
    have p := ih.add (by omega) 1 (by decide)
    rw [Int.natCast_one,Int.one_mul] at p
    rw [P]
    apply Z.change p <;> omega

theorem Z.reflect {n : Nat} {q t : Int} (h : Z n q t) (hn : 3≤n) :
    Z n (2*(DigitTransfer.mass cgU n:Int)-q) (2*((n:Int)-2)-t) := by
  obtain ⟨a,b,r,e,f⟩ := h
  obtain ⟨c,d,w,x,y⟩ := DigitTransfer.reflect r
  have := CDescent.slot_count hn
  exact ⟨c,d,w,by omega,by omega⟩

/-- Top spectrum with the sign chosen to fit reflection. -/
def Mirror (p : Nat) (s δ : Int) : Prop :=
  Z (T p) (E (T p)+50*s) ((T p:Int)-3-δ)

def Spectrum (k l : Nat) (s δ : Int) : Prop :=
  Z (T k+l) (E (T k+l+1)+triangleMass k-1-50*s) ((T k:Int)+l+k-1+δ)

/-- The domain is shortened to T k. The missing tail is padded with zeros
    when passing to Spectrum. -/
def Core (k l : Nat) (s δ : Int) : Prop :=
  Z (T k) (E (T k+l+1)+triangleMass k-1-50*s) ((T k:Int)+l+k-1+δ)

theorem Core.spectrum {k l : Nat} {s δ : Int} (h : Core k l s δ) :
    Spectrum k l s δ := Z.pad h (by omega : T k≤T k+l)

theorem tri_lower {k : Nat} (hk : 2≤k) : 3≤T k :=
  Nat.le_trans (by decide : 3≤T 2) (tri_mono hk)

theorem triE {k : Nat} (hk : 2≤k) :
    E (T (k+1))=P (T k)+triangleMass (k-1)-3 := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have h := block_sum p (p+1) (by omega) (tri_base p)
  have a := tri_step p
  have b := tri_step (p+1)
  rw [show T (p+1)+1+(p+1)=T (p+1+1) by omega,
      show T p+(p+1)=T (p+1) by omega] at h
  have m := mass_full (tri_lower (by omega : 2≤p+1+1))
  change E (T (p+1+1))=P (T (p+1))+triangleMass (p+1-1)-3
  rw [Nat.add_sub_cancel]; unfold E; omega

theorem triE_next {k : Nat} (hk : 2≤k) :
    E (T (k+1)+1)=P (T k)+triangleMass k-3 := by
  have h := tri_base k
  have m := mass_full (by have := tri_lower (by omega : 2≤k+1); omega : 3≤T (k+1)+1)
  unfold E; omega

theorem mirror_core {p : Nat} {s δ : Int} (hp : 2≤p) (h : Mirror p s δ) :
    Core (p+2) 0 s δ := by
  have a := tri_step p
  have b := tri_step (p+1)
  rw [show p+1+1=p+2 by omega] at b
  have tl := tri_lower hp
  have r := (Z.pad h (by omega : T p≤T (p+1))).reflect (by omega)
  have y := (r.add (by omega) 2 (by decide)).ones (by omega)
    (by omega : T (p+1)+1≤T (p+2))
  have en := triE_next (by omega : 2≤p+1)
  have eb := triE hp
  have ea : E (T (p+1))=(mass cgU (T (p+1)):Int)-cgU (T (p+1)) := rfl
  have ma := mass_full (by omega : 3≤T (p+1))
  have mb := mass_full tl
  have ex := triE_next hp
  have e1 := triangleMass.eq_2 p
  have e2 := triangleMass.eq_2 (p+1)
  have e3 : triangleMass p = triangleMass (p-1) + cgU (T p) := by
    rw [← Nat.sub_add_cancel (by omega : 1≤p)] at *
    rw [triangleMass,Nat.add_sub_cancel]
  have em : E (T p)=(mass cgU (T p):Int)-cgU (T p) := rfl
  have pm := P.eq_2 (T (p+1))
  simp only [Nat.succ_eq_add_one,show p+1+1=p+2 by omega] at e1 e2 en pm
  have ec := triE (by omega : 2≤p+1)
  rw [show p+1+1=p+2 by omega,Nat.add_sub_cancel] at ec
  unfold E at ec
  have mc := mass_full (tri_lower (by omega : 2≤p+2))
  unfold Core
  simp only [Nat.add_zero]
  apply Z.change y <;> omega

theorem core_next {k l : Nat} {s δ : Int} (hk : 3≤k) (hl : l≤k-2)
    (h : Core k l s δ) : Core (k+1) (l+1) s δ := by
  have a := tri_step k
  have low := tri_lower (by omega : 2≤k)
  have p := (Z.add h low 2 (by decide)).ones (by omega)
    (by omega : T k+1≤T k+l+1)
  have r := (p.add (by omega) 2 (by decide)).ones (by omega)
    (by omega : T k+l+1+1≤T (k+1))
  have x := block_identity (by omega : 2≤k) (by omega : l≤k+1)
  have z := triangleMass.eq_2 k
  have p1 := P.eq_2 (T k)
  have p2 := P.eq_2 (T k+l+1)
  simp only [Nat.succ_eq_add_one] at p1 p2 z
  have eb := triE (by omega : 2≤k)
  have m := mass_full (tri_lower (by omega : 2≤k+1))
  have t : triangleMass k=triangleMass (k-1)+cgU (T k) := by
    conv => lhs; rw [←Nat.sub_add_cancel (by omega : 1≤k),triangleMass]
    rw [Nat.sub_add_cancel (by omega : 1≤k)]
  unfold E at eb
  unfold Core
  rw [show T (k+1)+(l+1)+1=T (k+1)+2+l by omega]
  apply Z.change r <;> omega

#print axioms mirror_core
#print axioms core_next
end CGGap
