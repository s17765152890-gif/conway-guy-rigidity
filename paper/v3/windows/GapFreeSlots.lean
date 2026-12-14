import GapReflection
namespace CGGap
open BohmanWindow ConwayGuy JungPersistence

/-- Positions where the two subsets may agree. The two omitted indices
must not contribute multiplicity. -/
def blanks (f : Sign) : Nat → Nat
  | 0 => 0
  | n+1 => blanks f n + if (n=0 ∨ n=2) ∨ f n≠0 then 0 else 1

theorem blanks_step {n : Nat} (f : Sign) (hn : 3≤n) :
    blanks f (n+1)=blanks f n+if f n=0 then 1 else 0 := by
  rw [blanks]
  split <;> split <;> omega

theorem blanks_interval {a b : Nat} {f : Sign} (la : 3≤a) (le : a≤b)
    (t : ∀ i, a≤i → i<b → f i=0) : blanks f b=blanks f a+(b-a) := by
  induction le with
  | refl => simp
  | @step b le ih =>
    change a≤b at le
    change blanks f (b+1)=blanks f a+(b+1-a)
    rw [blanks_step _ (by omega),if_pos (t b le (by omega)),ih (fun i l u => t i l (by omega))]
    omega

theorem blanks_keep {a b : Nat} {f : Sign} (la : 3≤a) (le : a≤b)
    (t : ∀ i, a≤i → i<b → f i≠0) : blanks f b=blanks f a := by
  induction le with
  | refl => rfl
  | @step b le ih =>
    change a≤b at le
    change blanks f (b+1)=blanks f a
    rw [blanks_step _ (by omega),if_neg (t b le (by omega)),Nat.add_zero]
    exact ih (fun i l u => t i l (by omega))

theorem blanks_head {n : Nat} {f g : Sign} (e : ∀ i, i<n → (f i=0 ↔ g i=0)) :
    blanks f n=blanks g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blanks,blanks,ih (fun i l => e i (by omega))]
    simp only [ne_eq,e n (by omega)]

/-- The root B has two fewer free positions than the other families. -/
def fee (x : List Int) := if x=word rootB 10 then 2 else 0

theorem fork_free {r z b : Nat} {f : Sign} (hr : 5≤r) (t : ForkTail r z b f) :
    blanks f (K r)=blanks f (H r)+(z-(H r+1))+(K r-(b+1)) := by
  have h := (sizes hr).1
  have l := t.left
  have m := t.mid
  have k := t.right
  have x := blanks_step f (by omega : 3≤H r)
  have y := blanks_step f (by omega : 3≤b)
  rw [t.head,if_neg (by decide : (1:Int)≠0)] at x
  rw [t.pivot,if_neg (by decide : (-1:Int)≠0)] at y
  have u := blanks_interval (by omega : 3≤H r+1) (by omega : H r+1≤z) t.gap
  have v := blanks_keep (by omega : 3≤z) m (f:=f)
    (fun i a d => by rw [t.ones i a d]; decide)
  have w := blanks_interval (by omega : 3≤b+1) (by omega : b+1≤K r) t.suffix
  omega

theorem free_roots {z : Nat} {f : Sign} (e : f∈roots z) :
    blanks f 10+fee (word f 10)+2=1+(z-6) := by
  unfold roots at e
  split at e
  · next a => simp at e; subst z; subst f; decide +kernel
  split at e
  · next a => subst z; simp at e; rcases e with rfl|rfl <;> decide +kernel
  contradiction

theorem blanks_tree {r z : Nat} {f : Sign} (hr : 4≤r) (e : f∈trees r z) :
    blanks f (K r)+fee (word f 10)+2=T (r-3)+(z-H r) := by
  induction hr generalizing z f with
  | refl => exact free_roots e
  | @step r hr ih =>
    change 4≤r at hr
    have le : 5≤r+1 := by omega
    have h := (sizes le).1
    have w := (sizes le).2.1
    have k := tri_step (r-1)
    rw [Nat.sub_add_cancel (by omega : 1≤r)] at k
    change K r=H r+(r-1)+1 at k
    have hk : H (r+1)=K r := rfl
    rw [trees_step le] at e
    obtain ⟨b,mem,t⟩ := List.mem_flatMap.mp e
    obtain ⟨u,v,rfl⟩ := List.mem_map.mp t
    obtain ⟨l,m,d⟩ := pivot_mem.mp mem
    have range := cut_range le mem
    have tail := glue_tail u l m d
    have b0 := fork_free le tail
    have init (i : Nat) (a : i<K r) : glue (r+1) z b u i=u i := by
      simp [glue,show i<H (r+1) from a]
    have head : blanks (glue (r+1) z b u) (H (r+1))=blanks u (K r) :=
      blanks_head (fun i hi => by rw [init i hi])
    have root : word (glue (r+1) z b u) 10=word u 10 :=
      word_eq.mpr (fun i hi => init i (by omega))
    have prev := ih v
    have tri := tri_step (r-3)
    rw [show r-3+1=r+1-3 by omega] at tri
    change blanks (glue (r+1) z b u) (K (r+1))+fee (word (glue (r+1) z b u) 10)+2=
      T (r+1-3)+(z-H (r+1))
    rw [root,b0,head]
    omega

#print axioms blanks_step
#print axioms blanks_interval
#print axioms blanks_keep
#print axioms blanks_head
#print axioms fork_free
#print axioms free_roots
#print axioms blanks_tree
end CGGap
