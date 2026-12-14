import GapRun
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy DigitTransfer

/-- Exact high-side spectrum, including the odd offsets. -/
theorem high_spectrum {k l : Nat} {s δ : Int} (hk : 5≤k) (hl : l≤k+1)
    (hs : s=1 ∨ s= -1) (hd : 6≤δ) :
    Spectrum k l s δ ↔ ∃ p, 5≤p ∧ p+2+l≤k ∧ Mirror p s δ := by
  constructor
  · rintro ⟨q,t,r,w,ct⟩
    have a := tri_step k
    have low := tri_mono hk
    have five : T 5=15 := by decide
    have ident := block_identity (by omega : 2≤k) hl
    obtain ⟨v,hv,bias,dot,ramp⟩ := to_ramp (s:=s) (δ:=δ)
      (by omega : 3≤T k+l) (by omega : T k+l+2≤T (k+1)+2+l) r (by omega) (by omega)
    obtain ⟨p,hp,tm,mir,pos,ones⟩ := high_cut hv (by omega)
      (by have := ramp.1; omega) hs hd bias dot
    have gm := g_block k l hl
    rw [gm] at tm
    have pb : p+1≤k := by
      by_cases le : p+1≤k
      · exact le
      have lb := tri_mono (by omega : k+1≤p+1)
      have eq : T k+l=T (p+1) := by omega
      have big := tail_two ramp gm (by omega)
      rw [eq] at big
      have one := ones (T (p+1)+1) (by omega) (by have := tri_step (p+1); omega)
      omega
    have run := ramp_run hk hl rfl hv ramp
    have bd := run_length hv (by omega : 4≤p) pb (by omega : min (l+1) (k+1)≤k+1)
      (by omega) pos ones run
    exact ⟨p,hp,by omega,mir⟩
  · rintro ⟨p,hp,bd,mir⟩
    exact spread (by omega : 2≤p) bd mir

/-- Nonemptiness and the exact adjacent count have the same threshold. -/
theorem high_iff {k l : Nat} {s : Int} (hk : 5≤k) (hl : l≤k+1)
    (hs : s=1 ∨ s= -1) :
    (∃ δ : Int, 6≤δ ∧ Spectrum k l s δ) ↔ l+7≤k := by
  constructor
  · rintro ⟨δ,hd,h⟩
    obtain ⟨p,_,_,_⟩ := (high_spectrum hk hl hs hd).mp h
    omega
  · exact fun h => ⟨6,by decide,high_six hs h⟩

theorem six_iff {k l : Nat} {s : Int} (hk : 5≤k) (hl : l≤k+1)
    (hs : s=1 ∨ s= -1) : Spectrum k l s 6 ↔ l+7≤k :=
  ⟨fun h => (high_iff hk hl hs).mp ⟨6,by decide,h⟩,high_six hs⟩

theorem high_shift {k l : Nat} {s δ : Int} (hk : 5≤k) (hl : l≤k+1)
    (hs : s=1 ∨ s= -1) (hd : 6≤δ) :
    Spectrum (k+1) (l+1) s δ ↔ Spectrum k l s δ := by
  rw [high_spectrum (by omega : 5≤k+1) (by omega : l+1≤k+1+1) hs hd,
      high_spectrum hk hl hs hd]
  simp only [←Nat.add_assoc,Nat.add_le_add_iff_right]

theorem high_start {k : Nat} {s δ : Int} (hk : 5≤k)
    (hs : s=1 ∨ s= -1) (hd : 6≤δ) :
    Spectrum (k+1) 0 s δ ↔ Spectrum k 0 s δ ∨ Mirror (k-1) s δ ∧ 6≤k := by
  rw [high_spectrum (by omega : 5≤k+1) (by omega : 0≤k+1+1) hs hd,
      high_spectrum hk (by omega : 0≤k+1) hs hd]
  constructor
  · rintro ⟨p,lo,hi,h⟩
    by_cases eq : p=k-1
    · rw [eq] at h; exact Or.inr ⟨h,by omega⟩
    · exact Or.inl ⟨p,lo,by omega,h⟩
  · rintro (⟨p,lo,hi,h⟩|⟨h,lo⟩)
    · exact ⟨p,lo,by omega,h⟩
    · exact ⟨k-1,by omega,by omega,h⟩

theorem parity_dichotomy {k l : Nat} {s δ : Int} (hk : 5≤k) (hl : l≤k+1)
    (hs : s=1 ∨ s= -1) (even : ∃ z : Int, δ=2*z)
    (h : Spectrum k l s δ) : δ≤ -6 ∨ (6≤δ ∧ l+7≤k) := by
  by_cases high : 6≤δ
  · exact Or.inr ⟨high,(high_iff hk hl hs).mp ⟨δ,high,h⟩⟩
  left
  apply Classical.byContradiction; intro no
  obtain ⟨a,b,r,w,t⟩ := h
  refine block_gap (by omega : 2≤k) hl hs w ?_ r
  rw [show (b:Int)-((T k:Int)+l+k-1)=δ by omega]
  exact ⟨by omega,by omega,even⟩

#print axioms high_spectrum
#print axioms high_iff
#print axioms six_iff
#print axioms high_shift
#print axioms high_start
#print axioms parity_dichotomy
end CGGap
