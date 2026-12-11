import Class718

namespace EightRetained
open Lower

def kept (a b c : Nat) := ((seed.erase a).erase b).erase c
def base (a b c : Nat) := 718 :: kept a b c

def marks : List Nat → Nat
  | [] => 0
  | z::zs => 2^z ||| marks zs

theorem marked (zs : List Nat) (y : Nat) : (marks zs).testBit y = true ↔ y ∈ zs := by
  induction zs with
  | nil => simp [marks]
  | cons z zs ih => simp only [marks,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]; exact or_congr eq_comm Iff.rfl

/-- Outside the seed, strictly larger second slots that can survive the relaxed tests. -/
def targets (a b c x : Nat) : List Nat :=
  if (a,b,c) = (285,570,581) then
    if x=148 then [296,444] else if x=296 then [444] else []
  else if (a,b,c,x) = (285,433,570,148) then [296] else []

def usingSum (a b c : Nat) : Bool := decide (433 ∈ [a,b,c])

def cover (m a b c x : Nat) :=
  (2^(x+1)-1) ||| marks seed ||| m ||| (m <<< x) |||
    (if usingSum a b c then m >>> x else 0) ||| marks (targets a b c x)

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 10000

def checkTriple (a b c : Nat) : Bool :=
  (forbidden (kept a b c)).testBit 718 ||
    (List.range 718).all (fun x =>
      let m := forbidden (base a b c)
      decide (x ∈ seed) || m.testBit x ||
        decide (((2^718-1) &&& cover m a b c x) = 2^718-1))

def checkFirst (a : Nat) : Bool :=
  seed.all fun b => decide (b≤a) || seed.all (fun c => decide (c≤b) || checkTriple a b c)

private theorem first285 : checkFirst 285 = true := by decide
private theorem first433 : checkFirst 433 = true := by decide
private theorem first510 : checkFirst 510 = true := by decide
private theorem first550 : checkFirst 550 = true := by decide
private theorem first570 : checkFirst 570 = true := by decide
private theorem first581 : checkFirst 581 = true := by decide
private theorem first587 : checkFirst 587 = true := by decide
private theorem first590 : checkFirst 590 = true := by decide
private theorem first592 : checkFirst 592 = true := by decide
private theorem first593 : checkFirst 593 = true := by decide
private theorem first594 : checkFirst 594 = true := by decide

private theorem allFirst : seed.all checkFirst = true := by
  simp only [seed,List.all_cons,List.all_nil,Bool.true_and,first285,first433,first510,first550,first570,first581,first587,first590,first592,first593,first594]

theorem relaxed {a b c x y : Nat} (ha : a∈seed) (hb : b∈seed) (hc : c∈seed)
    (ab : a<b) (bc : b<c) (xy : x<y) (cap : y<718) (nx : x∉seed) (ny : y∉seed)
    (can718 : (forbidden (kept a b c)).testBit 718 = false)
    (fx : (forbidden (base a b c)).testBit x = false)
    (fy : (forbidden (base a b c)).testBit y = false)
    (fd : (forbidden (base a b c)).testBit (y-x) = false)
    (fs : usingSum a b c = true → (forbidden (base a b c)).testBit (x+y) = false) :
    y ∈ targets a b c x := by
  have r := List.all_eq_true.mp (List.all_eq_true.mp allFirst a ha) b hb
  have nba : ¬ b≤a := by omega
  change (decide (b≤a) || _) = true at r
  simp only [nba,decide_false,Bool.false_or] at r
  have q := List.all_eq_true.mp r c hc
  have ncb : ¬ c≤b := by omega
  change (decide (c≤b) || checkTriple a b c) = true at q
  simp only [ncb,decide_false,Bool.false_or,checkTriple,can718] at q
  have row := List.all_eq_true.mp q x (List.mem_range.mpr (by omega))
  simp only [nx,decide_false,fx,Bool.false_or,decide_eq_true_eq] at row
  have bit := congrArg (fun n : Nat => n.testBit y) row
  have noSeed : (marks seed).testBit y = false := by
    cases h : (marks seed).testBit y <;> simp_all [marked]
  have low : ¬y<x+1 := by omega
  apply (marked _ _).mp
  have fullBit : (2^718-1 : Nat).testBit y = true := by simpa only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using cap
  simp only [Nat.testBit_and,fullBit,Bool.true_and] at bit
  cases e : usingSum a b c with
  | false => simpa [cover,e,low,cap,noSeed,fy,fd] using bit
  | true => simpa [cover,e,low,cap,noSeed,fy,fd,fs e] using bit

def outcome (a b c x y : Nat) : Prop :=
  ((a,b,c)=(285,570,581) ∧ ((x,y)=(148,296) ∨ (x,y)=(296,444))) ∨
  ((a,b,c)=(285,433,570) ∧ (x,y)=(148,296))

theorem forced {a b c x y : Nat} (ha : a∈seed) (hb : b∈seed) (hc : c∈seed)
    (ab : a<b) (bc : b<c) (xy : x<y) (cap : y<718) (nx : x∉seed) (ny : y∉seed)
    (ssd : (sums (y::x::base a b c)).Nodup) : outcome a b c x y := by
  have coreND : (sums (base a b c)).Nodup :=
    (List.pairwise_append.mp (List.pairwise_append.mp ssd).1).1
  have can718 : (forbidden (kept a b c)).testBit 718 = false := by
    cases e : (forbidden (kept a b c)).testBit 718 with
    | false => rfl
    | true =>
      obtain ⟨u,hu,v,hv,he⟩ := witnesses e
      exact False.elim (separated coreND hu hv he)
  obtain ⟨fx,fy,fd,fs⟩ := fourTests xy ssd
  have h := relaxed ha hb hc ab bc xy cap nx ny can718 fx fy fd (fun _ => fs)
  unfold targets at h
  split at h
  next e =>
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
    split at h
    next ex =>
      subst x
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl ⟨rfl,Or.inl rfl⟩
      · exact False.elim ((by decide : (forbidden (base 285 570 581)).testBit (148+444) ≠ false) fs)
    next =>
      split at h
      next ex => simp_all [outcome]
      next => simp at h
  next =>
    split at h
    next e => simp_all [outcome]
    next => simp at h

/-- Any ordering of a seed with three distinct entries replaced by 718 and two fresh entries. -/
def ExactEight (l : List Nat) : Prop :=
  ∃ a∈seed, ∃ b∈seed, ∃ c∈seed, a<b ∧ b<c ∧ ∃ x y, 0<x ∧ x<y ∧ y<718 ∧
    x∉seed ∧ y∉seed ∧ l.Perm (y::x::base a b c)

def models : List (List Nat) :=
  [296::148::base 285 570 581,444::296::base 285 570 581,296::148::base 285 433 570]

theorem allPermutations {l : List Nat} (near : ExactEight l) (nd : (sums l).Nodup) :
    ∃ r∈models, l.Perm r := by
  obtain ⟨a,ha,b,hb,c,hc,ab,bc,x,y,_,xy,cap,nx,ny,p⟩ := near
  have h := forced ha hb hc ab bc xy cap nx ny ((sums_perm p).nodup_iff.mp nd)
  rcases h with ⟨h₁,h₂|h₂⟩ | ⟨h₁,h₂⟩ <;>
    simp only [Prod.mk.injEq] at h₁ h₂ <;>
    obtain ⟨rfl,rfl,rfl⟩ := h₁ <;> obtain ⟨rfl,rfl⟩ := h₂ <;>
    exact ⟨_,by simp [models],p⟩

theorem positive {r : List Nat} (hr : r∈models) : (sums r).Nodup := by
  have cert : models.all Class718.works = true := by decide
  exact Class718.works_sound (List.all_eq_true.mp cert r hr)

#print axioms allPermutations
#print axioms positive
#print axioms relaxed
#print axioms forced
end EightRetained
