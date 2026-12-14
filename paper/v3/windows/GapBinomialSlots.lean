import GapTwoSizes
namespace CGGap
open BohmanWindow ConwayGuy JungPersistence

theorem tally_add {α : Type} (f g : α → Nat) (l : List α) :
    tally (fun x => f x+g x) l=tally f l+tally g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold tally at *
    simp only [List.map_cons,List.sum_cons]; omega

theorem tally_zero {α : Type} (l : List α) : tally (fun _ => 0) l=0 := by
  induction l with
  | nil => rfl
  | cons a l ih => unfold tally at *; simp [ih]

def selectN {α : Type} (g : α → Nat) (k : Nat) (l : List α) :=
  tally (fun x => if g x=k then 1 else 0) l

theorem selectN_eq {α : Type} (g : α → Nat) (k : Nat) (l : List α) :
    selectN g k l=(l.filter fun x => decide (g x=k)).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold selectN tally at *
    rw [List.filter_cons,List.map_cons,List.sum_cons,ih]
    split <;> simp_all [Nat.add_comm]

namespace PairCode

theorem put_level {C : List Nat} {x : Nat} {l : List Pair} (nx : x∉C)
    (ok : ∀ p∈l, within C p) (d : Bits) (k : Nat) :
    selectN shared k (l.map (put x d))=
      if d.1=true ∧ d.2=true then
        (if k=0 then 0 else selectN shared (k-1) l)
      else selectN shared k l := by
  unfold selectN
  rw [tally_map]
  have e (p : Pair) (h : p∈l) := shared_put d (x:=x) (p:=p)
    (fun m => nx ((ok p h).1.subset m)) (fun m => nx ((ok p h).2.subset m))
  split
  · next a =>
      split
      · next b =>
        apply Eq.trans _ (tally_zero l)
        apply tally_congr
        intro p h
        rw [e p h,if_pos a,if_neg (by omega)]
      · next b =>
        apply tally_congr
        intro p h
        rw [e p h,if_pos a]
        split <;> split <;> omega
  next a =>
    apply tally_congr
    intro p h
    rw [e p h,if_neg a,Nat.add_zero]

theorem draw_level {C : List Nat} {x : Nat} {l : List Pair} (nx : x∉C)
    (ok : ∀ p∈l, within C p) (a : Int) (k : Nat) :
    selectN shared k (draw x a l)=selectN shared k l+
      if a=0 ∧ k≠0 then selectN shared (k-1) l else 0 := by
  have u := put_level nx ok (false,false) k
  have v := put_level nx ok (true,true) k
  have w := put_level nx ok (true,false) k
  have y := put_level nx ok (false,true) k
  simp only [Bool.false_eq_true,false_and,and_false,if_false,true_and,if_true] at u v w y
  by_cases e : a=0
  · simp only [draw,options,e,if_true,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    have z : ∀ A B, selectN shared k (A++B)=selectN shared k A+selectN shared k B :=
      fun _ _ => tally_append _ _ _
    rw [z,u,v]; by_cases no : k=0 <;> simp [no]
  by_cases s : a=1
  · simpa only [draw,options,if_neg e,if_pos s,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      e,false_and,if_false,Nat.add_zero] using w
  simp only [draw,options,if_neg e,if_neg s,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      e,false_and,if_false,Nat.add_zero,y]

theorem decode_level {n j : Nat} {f : Sign} (le : j≤n)
    (a : Early.Admissible n f) (nd : (core n j).Nodup) (k : Nat) :
    selectN shared k (decode n f j)=binom (blanks f j) k := by
  induction j generalizing k with
  | zero => cases k <;> simp [selectN,tally,decode,shared,blanks,binom]
  | succ j ih =>
    rw [decode,blanks]
    rw [core] at nd
    by_cases s : j=0 ∨ j=2
    · rw [if_pos s] at nd
      rw [if_pos s,if_pos (Or.inl s),Nat.add_zero]
      exact ih (by omega) nd k
    rw [if_neg s] at nd
    obtain ⟨nx,t⟩ := List.nodup_cons.mp nd
    have p := ih (by omega) t
    rw [if_neg s,draw_level nx (fun _ m => (decode_sound (by omega : j≤n) a m).1),p,p]
    by_cases e : f j=0
    · cases k <;> simp [s,e,binom,Nat.add_comm]
    simp [e]

#print axioms put_level
#print axioms draw_level
#print axioms decode_level
end PairCode
#print axioms tally_add
#print axioms tally_zero
#print axioms selectN_eq
end CGGap
