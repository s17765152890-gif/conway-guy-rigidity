import GapBallot
namespace CGGap
open BohmanWindow ConwayGuy JungPersistence

/-- Add any natural-valued statistic over a list. -/
def tally {α : Type} (w : α → Nat) (l : List α) := (l.map w).sum

theorem tally_append {α : Type} (w : α → Nat) (l k : List α) :
    tally w (l++k)=tally w l+tally w k := by
  unfold tally
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.cons_append,List.map_cons,List.sum_cons,ih,Nat.add_assoc]

theorem tally_flat {α β : Type} (w : β → Nat) (f : α → List β) (l : List α) :
    tally w (l.flatMap f)=tally (fun i => tally w (f i)) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,tally_append,ih]
    exact (List.sum_cons).symm

theorem tally_map {α β : Type} (w : β → Nat) (f : α → β) (l : List α) :
    tally w (l.map f)=tally (fun i => w (f i)) l := by
  unfold tally; rw [List.map_map]; rfl

theorem tally_congr {α : Type} {w v : α → Nat} {l : List α}
    (h : ∀ a, a∈l → w a=v a) : tally w l=tally v l := by
  unfold tally; rw [List.map_congr_left h]

theorem tally_one {α : Type} (l : List α) : tally (fun _ => 1) l=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold tally at *
    rw [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_comm]

theorem peel_range {z n : Nat} (lt : z<n) :
    ((List.range n).filter fun b => decide (z≤b))=
      z::((List.range n).filter fun b => decide (z+1≤b)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.filter_append]
    by_cases e : z=n
    · subst n
      have p : ((List.range z).filter fun b => decide (z≤b))=[] :=
        List.filter_eq_nil_iff.mpr (by intro b h; have := List.mem_range.mp h; simp; omega)
      have q : ((List.range z).filter fun b => decide (z+1≤b))=[] :=
        List.filter_eq_nil_iff.mpr (by intro b h; have := List.mem_range.mp h; simp; omega)
      simp [p,q]
    rw [ih (by omega),List.cons_append]
    simp [show z≤n by omega,show z+1≤n by omega]

theorem peel_pivot {r z : Nat} (hz : H r<z) (zk : z<K r) :
    pivots r z=z::pivots r (z+1) := by
  simpa only [pivots,hz,show H r<z+1 by omega,true_and] using
    (show (List.range (K r)).filter (fun b => decide (z≤b))=
      z::(List.range (K r)).filter (fun b => decide (z+1≤b)) from peel_range zk)

def score (w : List Int → Nat) (r z : Nat) :=
  tally (fun u => w (word u 10)) (trees r z)

theorem score_step {r : Nat} (w : List Int → Nat) (h : 5≤r+1) (z : Nat) :
    score w (r+1) z=tally (fun b => score w r (b-(r+1))) (pivots (r+1) z) := by
  unfold score
  rw [trees_step h,tally_flat]
  apply tally_congr; intro b _
  rw [tally_map]
  apply tally_congr; intro f _
  apply congrArg w
  apply word_eq.mpr
  have := (sizes h).1
  intro i l
  simp [glue,show i<H (r+1) by omega]

theorem score_low {r z : Nat} (w : List Int → Nat) (hr : 5≤r) (h : z≤H r ∨ K r≤z) :
    score w r z=0 := by
  have q : pivots r z=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro i e; have := List.mem_range.mp e; simp; omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  rw [score_step w hr,q]; rfl

theorem score_peel {r z : Nat} (w : List Int → Nat) (hr : 5≤r+1)
    (hz : H (r+1)<z) (zk : z<K (r+1)) :
    score w (r+1) z=score w r (z-(r+1))+score w (r+1) (z+1) := by
  rw [score_step w hr,score_step w hr,peel_pivot hz zk]
  exact List.sum_cons

#print axioms tally_append
#print axioms tally_flat
#print axioms tally_map
#print axioms tally_congr
#print axioms tally_one
#print axioms peel_range
#print axioms peel_pivot
#print axioms score_step
#print axioms score_low
#print axioms score_peel
end CGGap
