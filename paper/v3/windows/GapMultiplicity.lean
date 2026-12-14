import GapFreeSlots
namespace CGGap
open BohmanWindow ConwayGuy JungPersistence

theorem blanks_attach {m : Nat} {f : Sign} (hm : 2≤m)
    (e : f∈trees (m+3) (H (m+3)+1)) :
    blanks (attach m f) (N m)+fee (word f 10)+1=T m := by
  have h := blanks_tree (by omega : 4≤m+3) e
  have a := (bias_thresholds_ordered (by omega : 1≤m)).1
  have size := entry_floor (by omega : 1≤m)
  have eq := blanks_keep (by omega : 3≤JungEntry.K m) (Nat.le_of_lt a) (f:=attach m f)
    (fun i l _ => by unfold attach; rw [if_neg (by omega)]; split <;> decide)
  have head : blanks (attach m f) (JungEntry.K m)=blanks f (K (m+3)) :=
    blanks_head (fun i d => by simp [attach,show i<JungEntry.K m from d])
  rw [eq,head]
  rw [Nat.add_sub_cancel] at h
  omega

theorem blank_alternatives {m : Nat} {f : Sign} (hm : 2≤m)
    (g : GapRollback.Gap (N m) (GapRollback.target m) f) :
    blanks f (N m)+1=T m ∨ blanks f (N m)+3=T m := by
  have mem := (start_word_iff (by omega : 1≤m)).mpr g
  unfold startWords startList at mem
  rw [if_neg (by omega : m≠1),List.map_map] at mem
  obtain ⟨u,e,k⟩ := List.mem_map.mp mem
  have eq : blanks (attach m u) (N m)=blanks f (N m) :=
    blanks_head (fun i l => by rw [word_eq.mp k i l])
  have x := blanks_attach hm e
  unfold fee at x
  split at x <;> omega

theorem tally_scale {α : Type} (u : α → Nat) (k : Nat) (l : List α) :
    tally (fun x => k*u x) l=k*tally u l := by
  induction l with
  | nil => simp [tally]
  | cons a l ih =>
    unfold tally at *
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add,ih]

def price (x : List Int) := if x=word rootB 10 then 1 else 4
def expandedCount (m : Nat) := tally (fun f => 2^blanks f (N m)) (startList m)

theorem price_lemma {m : Nat} {f : Sign} (hm : 2≤m)
    (e : f∈trees (m+3) (H (m+3)+1)) :
    2^blanks (attach m f) (N m)=2^(T m-3)*price (word f 10) := by
  have h := blanks_attach hm e
  have lo := tri_mono hm
  change 3≤T m at lo
  unfold price
  unfold fee at h
  split
  · next b =>
      rw [if_pos b] at h
      rw [show blanks (attach m f) (N m)=T m-3 by omega,Nat.mul_one]
  next b =>
    rw [if_neg b] at h
    rw [show blanks (attach m f) (N m)=T m-3+2 by omega,Nat.pow_add]

theorem expanded_closed {m : Nat} (hm : 2≤m) :
    (expandedCount m:Int)=(2:Int)^(T m-3)*
      (4*reflCount (m-2) 1+5*reflCount (m-2) 2) := by
  have h := reflection price (m-2)
  rw [show m-2+5=m+3 by omega,show price (word rootA 10)=4 by decide +kernel,
    show price (word rootB 10)=1 by decide +kernel,show price (word rootC 10)=4 by decide +kernel,
    show ((1:Nat):Int)+((4:Nat):Int)=5 by decide] at h
  have e : expandedCount m=2^(T m-3)*score price (m+3) (H (m+3)+1) := by
    rw [expandedCount,startList,if_neg (by omega : m≠1),tally_map,score,←tally_scale]
    exact tally_congr (fun _ t => price_lemma hm t)
  rw [e,Int.natCast_mul,Int.natCast_pow,h]
  rfl

theorem expanded_first : expandedCount 1=2 := by decide +kernel

#print axioms blanks_attach
#print axioms blank_alternatives
#print axioms tally_scale
#print axioms price_lemma
#print axioms expanded_closed
#print axioms expanded_first
end CGGap
