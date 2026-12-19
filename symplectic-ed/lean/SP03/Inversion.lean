module
public import SP03.Cancellation

/-! All-rank arithmetic for the proposed degree formula.
The geometric interpretation of the input sequence is external. -/
@[expose] public section
namespace SP03
open Finset

theorem sum_lower_triangle (m : ℕ) (F : ℕ → ℕ → ℤ) :
    (∑ i ∈ range m, ∑ k ∈ range (i+1), F (i+1) (k+1)) =
      ∑ k ∈ range m, ∑ j ∈ range (m-k), F (k+1+j) (k+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ, sum_range_succ]
    simp only [show m+1-m=1 by omega, sum_range_one, Nat.add_zero]
    rw [← add_assoc, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have w := mem_range.mp hk
    rw [show m+1-k=m-k+1 by omega, sum_range_succ, show k+1+(m-k)=m+1 by omega]

def branchSum (m : ℕ) (C : ℕ → ℤ) : ℤ :=
  2^m + ∑ i ∈ range m, (2:ℤ)^(m-(i+1)) * cone m (i+1) C

theorem collapse (m : ℕ) (hm : 1 ≤ m) (C : ℕ → ℤ) :
    branchSum m C = 2^m + (-1:ℤ)^(m-1)*C m := by
  unfold branchSum cone
  simp only [← mul_assoc, mul_sum]
  congr 1
  rw [sum_lower_triangle m (fun r k =>
    (2:ℤ)^(m-r) * (-1)^(r-1) * obstruction (m-k) (r-k) * C k)]
  have single (k : ℕ) (hk : k ∈ range m) :
      (∑ j ∈ range (m-k), (2:ℤ)^(m-(k+1+j)) * (-1)^(k+1+j-1) *
       obstruction (m-(k+1)) (k+1+j-(k+1)) * C (k+1)) =
        (if k+1=m then (-1:ℤ)^(m-1) else 0)*C (k+1) := by
    have w := mem_range.mp hk
    simp only [Nat.add_sub_cancel_left, ← sum_mul]
    rw [show m-k=m-(k+1)+1 by omega, stratum_coefficient _ _ (by omega) (by omega)]
  rw [sum_congr rfl single, sum_eq_single_of_mem (m-1) (mem_range.mpr (by omega))]
  · simp [Nat.sub_add_cancel hm]
  · intro k _ hne
    simp [show k+1 ≠ m by omega]

/-- Coefficients of the reciprocal series in the squared-factorial basis. -/
def invWeight (n : ℕ) : ℤ :=
  (if n=0 then 1 else 0) -
    ∑ i ∈ range n, if h : i < n then
      invWeight (n-(i+1)) * ((4:ℤ)^(i+1) * (n.choose (i+1):ℤ)^2) else 0
termination_by n
decreasing_by omega

theorem convolution (n : ℕ) :
    (∑ j ∈ range (n+1), invWeight (n-j) * ((4:ℤ)^j * (n.choose j:ℤ)^2)) =
    if n=0 then 1 else 0 := by
  rw [sum_range_succ']
  simp only [Nat.sub_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one]
  conv => lhs; rhs; rw [invWeight]
  rw [add_comm, sub_add_eq_add_sub, add_sub_assoc]
  have h : (∑ i ∈ range n, invWeight (n-(i+1)) * ((4:ℤ)^(i+1) *
          (n.choose (i+1):ℤ)^2)) =
      ∑ i ∈ range n, if _ : i < n then
          invWeight (n-(i+1)) * ((4:ℤ)^(i+1) * (n.choose (i+1):ℤ)^2) else 0 :=
    sum_congr rfl fun i hi => by simp [mem_range.mp hi]
  rw [h, sub_self, add_zero]

theorem invert_bundle (m : ℕ) (hm : 1 ≤ m) (C : ℕ → ℤ) :
    (∑ i ∈ range m, invWeight (m-(i+1))*bundle m (i+1) C) = C m := by
  unfold bundle
  simp only [mul_sum]
  rw [sum_lower_triangle m (fun r k =>
    invWeight (m-r) * ((4:ℤ)^(r-k)*((m-k).choose (r-k):ℤ)^2*C k))]
  have single (k : ℕ) (hk : k ∈ range m) :
      (∑ j ∈ range (m-k), invWeight (m-(k+1+j)) * ((4:ℤ)^(k+1+j-(k+1)) *
       ((m-(k+1)).choose (k+1+j-(k+1)):ℤ)^2 * C (k+1))) =
        (if m-(k+1)=0 then (1:ℤ) else 0)*C (k+1) := by
    have w := mem_range.mp hk
    rw [show m-k=m-(k+1)+1 by omega, ← convolution, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [show m-(k+1+j)=m-(k+1)-j by omega, show k+1+j-(k+1)=j by omega]
    simp only [mul_assoc]
  rw [sum_congr rfl single, sum_eq_single_of_mem (m-1) (mem_range.mpr (by omega))]
  · simp [Nat.sub_add_cancel hm]
  · intro k hk hne
    have w := mem_range.mp hk
    simp [show m-(k+1) ≠ 0 by omega]

theorem degree_from_bundles (m : ℕ) (hm : 1 ≤ m) (C : ℕ → ℤ) :
    branchSum m C = 2^m + (-1:ℤ)^(m-1) *
      ∑ i ∈ range m, invWeight (m-(i+1))*bundle m (i+1) C := by
  rw [collapse m hm, invert_bundle m hm]
end SP03
