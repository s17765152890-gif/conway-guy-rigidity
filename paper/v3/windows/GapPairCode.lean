import GapMultiplicity
namespace CGGap
open BohmanWindow ConwayGuy JungPersistence

namespace PairCode
abbrev Pair := List Nat × List Nat
abbrev Bits := Bool × Bool

def add (x : Nat) (b : Bool) (l : List Nat) := if b then x::l else l
def put (x : Nat) (d : Bits) (p : Pair) : Pair := (add x d.1 p.1,add x d.2 p.2)
def sign (d : Bits) : Int := (if d.1 then 1 else 0)-(if d.2 then 1 else 0)
def options (a : Int) : List Bits :=
  if a=0 then [(false,false),(true,true)]
  else if a=1 then [(true,false)] else [(false,true)]
def within (C : List Nat) (p : Pair) := p.1.Sublist C ∧ p.2.Sublist C
def diff (p : Pair) : Int := (p.1.sum:Int)-p.2.sum

theorem options_spec (d : Bits) (a : Int) (l : -1≤a) (u : a≤1) :
    d∈options a ↔ sign d=a := by
  rcases d with ⟨_|_,_|_⟩ <;>
    rcases (show a= -1 ∨ a=0 ∨ a=1 by omega) with rfl|rfl|rfl <;> decide

theorem sign_unit (d : Bits) : -1≤sign d ∧ sign d≤1 := by
  rcases d with ⟨_|_,_|_⟩ <;> decide

theorem options_nd (a : Int) : (options a).Nodup := by
  unfold options; split
  · decide
  split <;> decide

theorem put_diff (x : Nat) (d : Bits) (p : Pair) :
    diff (put x d p)=diff p+sign d*(x:Int) := by
  rcases d with ⟨_|_,_|_⟩ <;> simp [put,add,diff,sign] <;> omega

theorem add_subset {C l : List Nat} (x : Nat) (b : Bool) (h : l.Sublist C) :
    (add x b l).Sublist (x::C) := by
  cases b
  · exact h.cons x
  · exact h.cons₂ x

theorem split_subset {C l : List Nat} {x : Nat} (h : l.Sublist (x::C)) :
    ∃ b L, L.Sublist C ∧ l=add x b L := by
  rcases List.sublist_cons_iff.mp h with a|⟨L,rfl,a⟩
  · exact ⟨false,l,a,rfl⟩
  · exact ⟨true,L,a,rfl⟩

theorem split_pair {C : List Nat} {x : Nat} {p : Pair} (h : within (x::C) p) :
    ∃ d q, within C q ∧ p=put x d q := by
  obtain ⟨s,l,a,e⟩ := split_subset h.1
  obtain ⟨t,r,b,f⟩ := split_subset h.2
  exact ⟨(s,t),(l,r),⟨a,b⟩,Prod.ext e f⟩

theorem add_inj {C l r : List Nat} {x : Nat} {a b : Bool} (nx : x∉C)
    (hl : l.Sublist C) (hr : r.Sublist C) (e : add x a l=add x b r) :
    a=b ∧ l=r := by
  cases a <;> cases b <;> simp [add] at *
  · exact e
  · subst l; exact False.elim (nx (hl.subset List.mem_cons_self))
  · subst r; exact False.elim (nx (hr.subset List.mem_cons_self))
  · exact e

theorem put_inj {C : List Nat} {x : Nat} {p q : Pair} {a b : Bits} (nx : x∉C)
    (hp : within C p) (hq : within C q) (e : put x a p=put x b q) :
    a=b ∧ p=q := by
  have u := add_inj nx hp.1 hq.1 (show add x a.1 p.1=add x b.1 q.1 from congrArg Prod.fst e)
  have v := add_inj nx hp.2 hq.2 (show add x a.2 p.2=add x b.2 q.2 from congrArg Prod.snd e)
  exact ⟨Prod.ext u.1 v.1,Prod.ext u.2 v.2⟩

def draw (x : Nat) (a : Int) (l : List Pair) :=
  (options a).flatMap fun d => l.map (put x d)

theorem draw_mem {x : Nat} {a : Int} {l : List Pair} {p : Pair}
    (h : -1≤a ∧ a≤1) :
    p∈draw x a l ↔ ∃ d q, q∈l ∧ sign d=a ∧ put x d q=p := by
  simp only [draw,List.mem_flatMap,List.mem_map,options_spec _ _ h.1 h.2]
  constructor
  · rintro ⟨d,e,q,m,rfl⟩; exact ⟨d,q,m,e,rfl⟩
  · rintro ⟨d,q,m,e,rfl⟩; exact ⟨d,e,q,m,rfl⟩

theorem draw_length (x : Nat) (a : Int) (l : List Pair) :
    (draw x a l).length=l.length * (if a=0 then 2 else 1) := by
  unfold draw options
  split
  · simp [Nat.mul_two]
  split <;> simp

theorem draw_nd {x : Nat} {l : List Pair} {C : List Nat} (a : Int)
    (nd : l.Nodup) (nx : x∉C) (ok : ∀ p∈l, within C p) : (draw x a l).Nodup := by
  unfold draw List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro d _
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun h k ne e => ne (put_inj nx (ok _ h) (ok _ k) e).2) nd
  · apply List.Pairwise.imp _ (options_nd a)
    intro b c ne u hu v hv e
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp hu
    obtain ⟨q,k,rfl⟩ := List.mem_map.mp hv
    exact ne (put_inj nx (ok p h) (ok q k) e).1

#print axioms options_spec
#print axioms sign_unit
#print axioms options_nd
#print axioms put_diff
#print axioms add_subset
#print axioms split_subset
#print axioms split_pair
#print axioms add_inj
#print axioms put_inj
#print axioms draw_mem
#print axioms draw_length
#print axioms draw_nd
end PairCode
end CGGap
