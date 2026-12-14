import GapForkShape
namespace CGGap
open BohmanWindow BohmanElim ConwayGuy JungPersistence

theorem fork_shift {r b : Nat} (hr : 5≤r) (lo : H r<b) (hi : b≤K r) :
    E (K r)-E b=retained (H r)-retained (b-r) := by
  have h := tri_step (r-2)
  rw [show r-2+1=r-1 by omega] at h
  change H r=T (r-2)+(r-2)+1 at h
  have x := tri_mono (by omega : 3≤r-2)
  change 6≤T (r-2) at x
  have k := (sizes hr).2.1
  have adv (i : Nat) (l : H r<i) (u : i<K r) :
      E (i+1)-retained (i+1-r)=E i-retained (i-r) := by
    have g := guide_block (r-2) (i-H r-1) (by omega)
    rw [show r-2+1=r-1 by omega] at g
    change cgP (H r+2+(i-H r-1))=T (r-2)+(i-H r-1) at g
    rw [show H r+2+(i-H r-1)=i+1 by omega,show T (r-2)+(i-H r-1)=i-r by omega] at g
    change p i=i-r at g
    rw [increment_E (by omega : 3≤i),g,show i+1-r=i-r+1 by omega,retained_succ (by omega)]
    unfold weight; omega
  have move (n : Nat) (le : b≤n) (up : n≤K r) :
      E n-retained (n-r)=E b-retained (b-r) := by
    induction le with
    | refl => rfl
    | @step n le ih =>
      change b≤n at le
      change n+1≤K r at up
      exact (adv n (by omega) (by omega)).trans (ih (by omega))
  have e := move (K r) hi (Nat.le_refl _)
  rw [show K r-r=H r by omega] at e; omega

theorem high_zeros {f : Sign} {a n : Nat} (lo : 3≤a) (le : a≤n)
    (tail : ∀ i, a≤i → i<n → f i=0) :
    dw f n=dw f a+(retained n-retained a) ∧ dc f n=dc f a+((n-a:Nat):Int) := by
  induction le with
  | refl => simp
  | @step n le ih =>
    simp only [Nat.succ_eq_add_one]
    have h := ih (fun i l u => tail i l (by omega))
    have adv := dw_inc f (Nat.le_trans lo le)
    rw [tail n le (by omega),Int.sub_zero,Int.one_mul] at adv
    have := retained_succ (Nat.le_trans lo le)
    change a≤n at le
    omega

theorem ForkTail.small {r z b : Nat} {f : Sign} (t : ForkTail r z b f)
    (a : Early.Admissible (H r) f) : Early.Admissible (K r) f := by
  refine ⟨?_,a.2⟩
  intro i u
  by_cases h : i<H r
  · exact a.1 i h
  by_cases e : i=H r
  · rw [e,t.head]; decide
  by_cases k : i<z
  · rw [t.gap i (by omega) k]; decide
  by_cases l : i<b
  · rw [t.ones i (by omega) l]; decide
  by_cases m : i=b
  · rw [m,t.pivot]; decide
  rw [t.suffix i (by omega) u]; decide

theorem ForkTail.bridge {r z b : Nat} {f : Sign} (hr : 5≤r) (t : ForkTail r z b f) :
    Fork r z f ↔ Fork (r-1) (b-r) f := by
  obtain ⟨h,k,_⟩ := sizes hr
  have prev := tri_step (r-2)
  rw [show r-2+1=r-1 by omega] at prev
  change H r=T (r-2)+(r-2)+1 at prev
  have a := t.left
  have d := t.mid
  have u := t.right
  have x := fork_shift hr (by omega : H r<b) (by omega)
  have p := high_ones (by omega : 3≤H r) (by omega : H r≤H r+1)
    (f:=f) (fun i l e => by rw [show i=H r by omega,t.head])
  have q := high_zeros (by omega : 3≤H r+1) (by omega : H r+1≤z) t.gap
  have y := high_ones (by omega : 3≤z) d t.ones
  have z' := dw_inc f (by omega : 3≤b)
  rw [t.pivot,show (1:Int)- -1=2 by decide] at z'
  have v := high_zeros (by omega : 3≤b+1) (by omega : b+1≤K r) t.suffix
  have left := retained_succ (by omega : 3≤H r)
  have right := retained_succ (by omega : 3≤b)
  change retained (K r)-weight (K r)-(retained b-weight b)=_ at x
  change _ ↔ Early.Admissible (H r) f ∧ dw f (H r)=retained (b-r)+weight (H r)-50 ∧
      dc f (H r)=((b-r:Nat):Int)-3
  constructor
  · rintro ⟨adm,w,c⟩
    exact ⟨adm_cut adm (by omega),by omega,by omega⟩
  · rintro ⟨adm,w,c⟩
    exact ⟨t.small adm,by omega,by omega⟩

theorem ForkTail.unique {r z b b' : Nat} {f : Sign} (t : ForkTail r z b f)
    (t' : ForkTail r z b' f) : b=b' := by
  by_cases e : b<b'
  · have := t.suffix b' e t'.right; rw [t'.pivot] at this; contradiction
  by_cases d : b'<b
  · have := t'.suffix b d t.right; rw [t.pivot] at this; contradiction
  omega

#print axioms fork_shift
#print axioms high_zeros
#print axioms ForkTail.small
#print axioms ForkTail.bridge
#print axioms ForkTail.unique
end CGGap
