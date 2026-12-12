import Class718
import ConwayGuy

namespace FixedTotal
open Lower

/-- Nonnegative signed differences of two subset sums of C. -/
def InD (C : List Nat) (d : Nat) := ∃ u∈sums C, ∃ v∈sums C, u=v+d

theorem bit_iff (C : List Nat) (d : Nat) :
    (forbidden C).testBit d=true ↔ InD C d := by
  refine ⟨witnesses,?_⟩
  rintro ⟨u,hu,v,hv,e⟩
  rw [forbidden,Nat.testBit_shiftRight]
  exact Class718.maskComplete hu hv (by omega)

theorem total_absent {C : List Nat} {a b x y : Nat}
    (old : (sums (b::a::C)).Nodup) (total : x+y=a+b) : ¬ InD C (x+y) := by
  rintro ⟨u,hu,v,hv,e⟩
  exact separated old (keep hu) (takeElem (a:=a) hv) (by omega)

private theorem extend {C : List Nat} {d : Nat} (core : (sums C).Nodup)
    (h : ¬InD C d) : (sums (d::C)).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨core,List.pairwise_map.mpr (core.imp (by intro u v ne eq; apply ne; omega)),?_⟩
  intro u hu z hz eq
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
  exact h ⟨u,hu,v,hv,eq⟩

private theorem ordered {C : List Nat} {a b x y : Nat}
    (old : (sums (b::a::C)).Nodup) (total : x+y=a+b) (lt : x<y) :
    (sums (y::x::C)).Nodup ↔ ¬InD C x ∧ ¬InD C y ∧ ¬InD C (y-x) := by
  constructor
  · intro nd
    obtain ⟨p,q,r,_⟩ := fourTests lt nd
    simp only [← bit_iff,p,q,r]; decide
  · rintro ⟨nx,ny,ng⟩
    have core : (sums C).Nodup := (List.pairwise_append.mp (List.pairwise_append.mp old).1).1
    apply extend (extend core nx)
    rintro ⟨u,hu,v,hv,e⟩
    simp only [sums,List.mem_append,List.mem_map] at hu hv
    rcases hu with hu|⟨p,hp,rfl⟩ <;> rcases hv with hv|⟨q,hq,rfl⟩
    · exact ny ⟨u,hu,v,hv,e⟩
    · exact total_absent old total ⟨u,hu,q,hq,by omega⟩
    · exact ng ⟨p,hp,v,hv,by omega⟩
    · exact ny ⟨p,hp,q,hq,by omega⟩

/-- Jung §3, equal-total case. Lists represent all elements with multiplicity,
so any collision with the retained core is detected by the tests. -/
theorem three_tests {C : List Nat} {a b x y : Nat}
    (old : (sums (b::a::C)).Nodup) (total : x+y=a+b) (ne : x≠y) :
    (sums (y::x::C)).Nodup ↔
    ¬InD C x ∧ ¬InD C y ∧ ¬InD C ((x-y)+(y-x)) := by
  by_cases lt : x<y
  · simpa [Nat.sub_eq_zero_of_le (Nat.le_of_lt lt)] using ordered old total lt
  · have lt' : y<x := by omega
    have p : (y::x::C).Perm (x::y::C) := List.Perm.swap _ _ _
    rw [(sums_perm p).nodup_iff,ordered old (show y+x=a+b by omega) lt']
    simp [Nat.sub_eq_zero_of_le (Nat.le_of_lt lt'),and_left_comm]

namespace Jung13
def C : List Nat := [1120,1690,1975,2123,2200,2240,2260,2271,2277,2280,2283]
def seed := ConwayGuy.cgTailAux 13 13
def exampleRow := 2567::1999::C
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000
theorem deletion : (seed.erase 2282).erase 2284=C := by decide

theorem benchmark : seed.take 2=[1120,1690] ∧ (seed.take 2).sum=2810 := by decide

theorem regression : exampleRow.Nodup ∧ exampleRow.length=13 ∧
    (seed.filter exampleRow.contains).length=11 ∧ exampleRow.max?=some 2567 ∧
    2567<2810 ∧ (sums exampleRow).Nodup := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
  apply (three_tests (a:=2282) (b:=2284) (x:=1999) (y:=2567) (C:=C)
    (Class718.works_sound (by decide)) (by decide) (by decide)).mpr
  simp only [← bit_iff]
  decide

#print axioms FixedTotal.total_absent
#print axioms FixedTotal.three_tests
#print axioms benchmark
#print axioms deletion
#print axioms regression
end Jung13
end FixedTotal
