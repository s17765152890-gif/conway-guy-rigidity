import Coverage
namespace SevenProof
open Lower

def marks : List Nat → Nat
| [] => 0
| a::r => 2^a ||| marks r

theorem marked (r : List Nat) (j : Nat) : (marks r).testBit j=true ↔ j∈r := by
  induction r with
  | nil => simp [marks]
  | cons a r ih =>
    simp only [marks,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def fresh := marks ((List.range 718).filter (fun j => decide (j∉seed)))
theorem freshBit {j : Nat} (h : j<718) (e : j∉seed) : fresh.testBit j=true := by
  apply (marked _ _).mpr
  simp [h,e]

def idx : List Nat → Nat → Nat
| [], _ => 0
| s::r, m => if 2^s≤m then s+idx r (m>>>s) else idx r m

def allBits (p : Nat → Bool) : Nat → Nat → Bool
| 0,m => decide (m=0)
| n+1,m => if m=0 then true else
  let i := idx [512,256,128,64,32,16,8,4,2,1] (m ^^^ (m &&& (m-1)))
  p i && allBits p n (m ^^^ 2^i)

theorem bits_sound (p : Nat → Bool) (n m j : Nat) (ok : allBits p n m=true)
    (bit : m.testBit j=true) : p j=true := by
  induction n generalizing m with
  | zero => simp [allBits] at ok; simp [ok] at bit
  | succ n ih =>
    by_cases em : m=0
    · simp [em] at bit
    · simp only [allBits,if_neg em,Bool.and_eq_true] at ok
      let i := idx [512,256,128,64,32,16,8,4,2,1] (m ^^^ (m &&& (m-1)))
      by_cases eq : i=j
      · exact eq ▸ (show p i=true from ok.1)
      · apply ih _ ok.2
        simp [Nat.testBit_xor,Nat.testBit_two_pow,eq,bit,i] at *

def denied (t : List Nat) (a : Nat) := forbidden t ||| (2^(a+1)-1)
def allowed (t : List Nat) (a : Nat) := fresh ^^^ (fresh &&& denied t a)
theorem clear {t : List Nat} {j : Nat} (h : (sums (j::t)).Nodup) :
    (forbidden t).testBit j=false := by
  cases b : (forbidden t).testBit j with
  | false => rfl
  | true =>
    obtain ⟨u,hu,v,hv,e⟩ := witnesses b
    exact False.elim (separated h hu hv e)

theorem deny_false {t : List Nat} {a j : Nat} (lt : a<j) (h : (sums (j::t)).Nodup) :
    (denied t a).testBit j=false := by
  simp [denied,Nat.testBit_or,clear h,Nat.testBit_two_pow_sub_one,show ¬j<a+1 by omega]

theorem allow_true {t : List Nat} {a j : Nat} (lt : a<j) (fj : fresh.testBit j=true)
    (h : (sums (j::t)).Nodup) : (allowed t a).testBit j=true := by
  simp [allowed,Nat.testBit_xor,Nat.testBit_and,fj,deny_false lt h]

def check (k : List Nat) : Bool :=
  (forbidden k).testBit 718 ||
  let b := 718::k
  allBits (fun x => allBits (fun y =>
    decide (592∈k ∧ x=148 ∧ y=296) ||
    decide ((fresh &&& denied (y::x::b) y)=fresh)) 718 (allowed (x::b) x)) 718 (allowed b 0)

theorem forced_of_checks (cert : ∀ k∈pick 7 seed, check k=true)
    {l : List Nat} (nd : l.Nodup) (len : l.length=11) (hm : 718∈l)
    (pos : ∀ z∈l, 0<z) (cap : ∀ z∈l, z≤718)
    (overlap : (seed.filter l.contains).length=7) (ds : (sums l).Nodup) :
    148∈l ∧ 296∈l ∧ 592∈l := by
  obtain ⟨k,hk,x,y,z,lx,xy,yz,zm,ex,ey,ez,p⟩ := decompose nd len hm pos cap overlap
  have hz := (sums_perm p).nodup_iff.mp ds
  have hy := (List.pairwise_append.mp hz).1
  have hx := (List.pairwise_append.mp hy).1
  have hb := (List.pairwise_append.mp hx).1
  have ok := cert k hk
  simp only [check,clear hb,Bool.false_or] at ok
  have px := bits_sound _ _ _ _ ok (allow_true lx (freshBit (by omega) ex) hx)
  have py := bits_sound _ _ _ _ px (allow_true xy (freshBit (by omega) ey) hy)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at py
  rcases py with ⟨sk,rfl,rfl⟩|impossible
  · simp [p.mem_iff,sk]
  · have bad := congrArg (fun m : Nat => m.testBit z) impossible
    simp [Nat.testBit_and,freshBit zm ez,deny_false yz hz] at bad

#print axioms forced_of_checks
end SevenProof
