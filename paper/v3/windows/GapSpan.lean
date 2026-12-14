import GapEscape

namespace CGGap
open BohmanWindow BohmanElim ConwayGuy

def span (k m i : Nat) := min m (c i) - k
def rest (v : Vec) (m k : Nat) : Vec := fun i => v i - w v m (k+1) i

theorem full_row {m k : Nat} {v : Vec} (gk : g m≤k)
    (last : 0<v m) (st : ∀ j, k<j → j<m → -1≤v j-v (j+1))
    (first : rho v m (k+1)=1) :
    ∀ i, k<i → i≤m → rho v m i=1 := by
  intro i lo hi
  induction lo with
  | refl => exact first
  | @step i hlo ih =>
    change k+1≤i at hlo
    change i+1≤m at hi
    have a := ih (by omega)
    have b := rho_tail_step v (by omega : i<m) (by omega)
    have p := tail_above last st (by omega : g m≤i+1) (by omega) hi
    have x := st i hlo (by omega)
    change rho v m (i+1)=1
    omega

theorem rest_data {m k : Nat} {v : Vec} (lt : k<m) (gk : g m≤k) (lo : 2≤k)
    (ones : ∀ i, k<i → i≤m → rho v m i=1) :
    dot k (rest v m k)=dot m v ∧
    rest v m k k=v k-v (k+1)+2 ∧
    ∀ i, i≤k → rest v m k i=v i+(span k m i:Int) := by
  have sums (i : Nat) (hi : k≤i) (up : i≤m) :
      total (rho v m) i=total (rho v m) k+(i:Int)-k := by
    induction hi with
    | refl => omega
    | @step i h ih =>
      change k≤i at h
      have eq := ih (by omega)
      change total (rho v m) (i+1)=_
      rw [total,ones (i+1) (by omega) up]
      omega
  have form (i : Nat) (hi : i≤k) : rest v m k i=v i+(span k m i:Int) := by
    unfold rest span
    rw [below_front v m (k+1) i (by omega)]
    rw [Nat.add_sub_cancel]
    by_cases bg : k≤min m (c i)
    · rw [Nat.min_eq_left bg,sums _ bg (by omega)]
      omega
    rw [Nat.min_eq_right (by omega : min m (c i)≤k)]
    omega
  refine ⟨?_,?_,form⟩
  · have eq : dot m (rest v m k)=dot m v := by
      have lin : dot m (rest v m k)=dot m v+(-1)*dot m (w v m (k+1)) := by
        unfold dot
        rw [← total_lin]
        apply total_congr
        intro j _ _
        simp [rest,Int.add_mul,Int.sub_eq_add_neg,Int.neg_mul]
      rw [lin,w_dot v m (k+1) (by omega)]; simp
    have tr : dot m (rest v m k)=dot k (rest v m k) := by
      unfold dot
      have z : total (fun j => rest v m k j*d j) m =
          total (fun j => if j≤k then rest v m k j*d j else 0) m := by
        apply total_congr
        intro j hj up
        by_cases e : j≤k
        · rw [if_pos e]
        rw [if_neg e,rest,right_agreement v (by omega : k+1≤j) up]; simp
      rw [z,cut,Nat.min_eq_right (by omega : k≤m)]
    omega
  · have x := rho_tail_sum v (by omega : k+1≤m) (by omega)
    have s := sums m (by omega) (by omega)
    have ss := sums (k+1) (by omega) (by omega)
    have one := ones (k+1) (by omega) (by omega)
    rw [form k (by omega),span,Nat.min_eq_left (max_iff.mpr gk)]
    omega

theorem span_mono {m k i : Nat} :
    span k m i≤span k m (i+1) := by
  have := c_inc i
  unfold span; omega

theorem span_off {m k i : Nat} (hi : i<g (k+1)) : span k m i=0 := by
  have c0 : c i<k+1 := by
    by_cases h : k+1≤c i
    · have := max_iff.mp h; omega
    omega
  unfold span; omega

theorem span_first {r m : Nat} (hr : 6≤r) (lo : K r<m) :
    span (K r) m (H r)=0 ∧ 1≤span (K r) m (H r+1) ∧
    span (K r) m (H r+1)≤2 := by
  obtain ⟨_,_,_,a,b⟩ := boundaries hr
  unfold span
  rw [a,b]; omega

theorem span_mid {r m i : Nat} (hr : 6≤r) (lo : H r<i) (hi : i<K r) :
    span (K r) m i=min m (K r+1+(i-H r))-K r ∧
    span (K r) m (i+1)=min m (K r+2+(i-H r))-K r := by
  have ⟨_,k,_⟩ := sizes (show 5≤r by omega)
  have ci (j : Nat) (jl : H r<j) (jh : j≤K r) : c j=K r+1+(j-H r) := by
    have h := c_interior (r-1) (j-H r-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1≤r)] at h
    change c (H r+1+(j-H r-1))=K r+2+(j-H r-1) at h
    rwa [show H r+1+(j-H r-1)=j by omega,show K r+2+(j-H r-1)=K r+1+(j-H r) by omega] at h
  unfold span
  rw [ci i lo (by omega),ci (i+1) (by omega) (by omega)]
  omega

#print axioms full_row
#print axioms rest_data
#print axioms span_first
#print axioms span_mid
end CGGap
