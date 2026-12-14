import Lab

namespace Lower

def seed : List Nat := [285,433,510,550,570,581,587,590,592,593,594]

/-- Bit i records a signed subset sum, offset by the sum of the core. -/
def differences : List Nat → Nat
  | [] => 1
  | a :: t =>
    let m := differences t
    m ||| (m <<< a) ||| (m <<< (a+a))

theorem keep {a u : Nat} {t : List Nat} (h : u ∈ sums t) : u ∈ sums (a::t) :=
  List.mem_append_left _ h

theorem takeElem {a u : Nat} {t : List Nat} (h : u ∈ sums t) : u+a ∈ sums (a::t) :=
  List.mem_append_right _ (List.mem_map.mpr ⟨u,h,rfl⟩)

theorem difference_sound (t : List Nat) (i : Nat)
    (h : (differences t).testBit i = true) :
    ∃ u ∈ sums t, ∃ v ∈ sums t, i + v = t.sum + u := by
  induction t generalizing i with
  | nil =>
    have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    exact ⟨0, by decide, 0, by decide, by simpa using this⟩
  | cons a t ih =>
    simp only [differences, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.sum_cons]
    rcases h with ((h | ⟨h₁,h₂⟩) | ⟨h₁,h₂⟩)
    · obtain ⟨u,hu,v,hv,he⟩ := ih _ h
      exact ⟨u,keep hu,v+a,takeElem hv,by omega⟩
    · obtain ⟨u,hu,v,hv,he⟩ := ih _ h₂
      exact ⟨u,keep hu,v,keep hv,by omega⟩
    · obtain ⟨u,hu,v,hv,he⟩ := ih _ h₂
      exact ⟨u+a,takeElem hu,v,keep hv,by omega⟩

def forbidden (t : List Nat) : Nat := differences t >>> t.sum

theorem witnesses {t : List Nat} {d : Nat} (h : (forbidden t).testBit d = true) :
    ∃ u ∈ sums t, ∃ v ∈ sums t, u = v+d := by
  rw [forbidden, Nat.testBit_shiftRight] at h
  obtain ⟨u,hu,v,hv,he⟩ := difference_sound _ _ h
  exact ⟨u,hu,v,hv,by omega⟩

theorem separated {t : List Nat} {a : Nat} (h : (sums (a::t)).Nodup)
    {u v : Nat} (hu : u ∈ sums t) (hv : v ∈ sums t) : u ≠ v+a :=
  (List.pairwise_append.mp h).2.2 u hu _ (List.mem_map.mpr ⟨v,hv,rfl⟩)

theorem fourTests {t : List Nat} {x y : Nat} (lt : x < y)
    (h : (sums (y::x::t)).Nodup) :
    (forbidden t).testBit x = false ∧ (forbidden t).testBit y = false ∧
    (forbidden t).testBit (y-x) = false ∧ (forbidden t).testBit (x+y) = false := by
  have hx : (sums (x::t)).Nodup := (List.pairwise_append.mp h).1
  suffices ∀ d, d=x ∨ d=y ∨ d=y-x ∨ d=x+y → (forbidden t).testBit d = false by
    exact ⟨this _ (by simp),this _ (by simp),this _ (by simp),this _ (by simp)⟩
  intro d hd
  cases hb : (forbidden t).testBit d with
  | false => rfl
  | true =>
    obtain ⟨u,hu,v,hv,eq⟩ := witnesses hb
    exfalso
    rcases hd with rfl | rfl | rfl | rfl
    · exact separated hx hu hv eq
    · exact separated h (keep hu) (keep hv) eq
    · exact separated h (takeElem hu) (keep hv) (by omega)
    · exact separated h (keep hu) (takeElem hv) (by omega)

def core (a b : Nat) := (seed.erase a).erase b

def covered (m a b x : Nat) : Nat :=
  (2^(x+1)-1) ||| m ||| (m <<< x) ||| (m >>> x) ||| (if x=a then 2^b else 0)

def checkCore (a b : Nat) : Bool :=
  let m := forbidden (core a b)
  let full := 2^718-1
  (List.range 718).all fun x =>
    m.testBit x || decide ((full &&& covered m a b x) = full)

set_option maxRecDepth 10000
set_option exponentiation.threshold 10000

theorem checkedCore {a b x y : Nat} (cert : checkCore a b = true)
    (lt : x < y) (bound : y ≤ 717) (h : (sums (y::x::core a b)).Nodup) :
    x=a ∧ y=b := by
  obtain ⟨fx,fy,fd,fs⟩ := fourTests lt h
  have row := List.all_eq_true.mp cert x (List.mem_range.mpr (by omega))
  change ((forbidden (core a b)).testBit x || decide _) = true at row
  simp only [fx, Bool.false_or, decide_eq_true_eq] at row
  have bit := congrArg (fun n : Nat => n.testBit y) row
  have hy : y < 718 := by omega
  have hlow : ¬ y < x+1 := by omega
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, hy, decide_true,
    Bool.true_and, covered, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    hlow, decide_false, fy, fd, fs, Bool.false_or, Bool.and_false] at bit
  split at bit
  next he =>
    exact ⟨he, (of_decide_eq_true (Nat.testBit_two_pow ▸ bit)).symm⟩
  next => simp at bit

def block (a : Nat) : Bool := seed.all fun b => decide (b ≤ a) || checkCore a b

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem block285 : block 285 = true := by decide
private theorem block433 : block 433 = true := by decide
private theorem block510 : block 510 = true := by decide
private theorem block550 : block 550 = true := by decide
private theorem block570 : block 570 = true := by decide
private theorem block581 : block 581 = true := by decide
private theorem block587 : block 587 = true := by decide
private theorem block590 : block 590 = true := by decide
private theorem block592 : block 592 = true := by decide
private theorem block593 : block 593 = true := by decide
private theorem block594 : block 594 = true := by decide

private theorem allBlocks : seed.all block = true := by
  simp only [seed, List.all_cons, List.all_nil, block285, block433, block510, block550, block570, block581, block587, block590, block592, block593, block594, Bool.true_and]

theorem core717 {a b x y : Nat} (ha : a ∈ seed) (hb : b ∈ seed) (hab : a < b)
    (hxy : x < y) (hy : y ≤ 717) (h : (sums (y::x::core a b)).Nodup) :
    x=a ∧ y=b := by
  have ba := List.all_eq_true.mp allBlocks a ha
  have row := List.all_eq_true.mp ba b hb
  change (decide (b ≤ a) || checkCore a b) = true at row
  have nba : ¬ b ≤ a := by omega
  simp only [nba, decide_false, Bool.false_or] at row
  exact checkedCore row hxy hy h

theorem sums_perm {l r : List Nat} (p : l.Perm r) : (sums l).Perm (sums r) := by
  induction p with
  | nil => exact .refl _
  | cons a _ ih => exact ih.append (ih.map (· + a))
  | swap a b t =>
    simp only [sums, List.map_append, List.map_map, Function.comp_def, List.append_assoc]
    simp only [Nat.add_right_comm _ b a]
    exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- Delete any two distinct seed entries and insert a pair; permutations are immaterial.
Reinsertion includes the zero- and one-replacement cases. -/
def TwoReplacements (l : List Nat) : Prop :=
  ∃ a ∈ seed, ∃ b ∈ seed, a < b ∧ ∃ x y : Nat, 0 < x ∧ x < y ∧ l.Perm (y::x::core a b)

theorem unique717 (l : List Nat) (near : TwoReplacements l)
    (bound : ∀ z ∈ l, z ≤ 717) (distinct : (sums l).Nodup) : l.Perm seed := by
  obtain ⟨a,ha,b,hb,hab,x,y,_,hxy,p⟩ := near
  have hy := bound y (p.mem_iff.mpr (by simp))
  obtain ⟨ex,ey⟩ := core717 ha hb hab hxy hy ((sums_perm p).nodup_iff.mp distinct)
  subst x
  subst y
  have hrest : b ∈ seed.erase a := (List.mem_erase_of_ne (by omega)).mpr hb
  exact p.trans ((List.Perm.swap _ _ _).trans
    (((List.perm_cons_erase hrest).symm.cons a).trans (List.perm_cons_erase ha).symm))

theorem exclude593 (l : List Nat) (near : TwoReplacements l)
    (bound : ∀ z ∈ l, z ≤ 593) : ¬ (sums l).Nodup := by
  intro h
  have p := unique717 l near (fun z hz => Nat.le_trans (bound z hz) (by decide)) h
  have hmem : 594 ∈ seed := by decide
  have := bound 594 (p.mem_iff.mpr hmem)
  omega

#print axioms core717
#print axioms unique717
#print axioms exclude593
end Lower
