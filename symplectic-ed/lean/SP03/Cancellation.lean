module
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! The combinatorial part of the Euler obstruction and rank argument. -/
@[expose] public section
open Finset
namespace SP03

def obstruction (a h : ℕ) : ℤ := 2^h * a.choose h

theorem vertex_recurrence (a h : ℕ) (hp : 0 < h) :
    obstruction a h = ∑ j ∈ range h,
      (-1:ℤ)^j * 2^(j+1) * a.choose (j+1) * obstruction (a-(j+1)) (h-(j+1)) := by
  have sum := Int.alternating_sum_range_choose_of_ne hp.ne'
  rw [sum_range_succ'] at sum
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_succ, mul_neg] at sum
  have s : (∑ i ∈ range h, (-1:ℤ)^i * h.choose (i+1)) = 1 := by
    simp only [neg_mul, sum_neg_distrib] at sum
    omega
  calc
    _ = obstruction a h * ∑ i ∈ range h, (-1:ℤ)^i * h.choose (i+1) := by rw [s, mul_one]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have ih : i+1 ≤ h := Finset.mem_range.mp hi
      have binom := congrArg (fun x : ℕ => (x:ℤ)) (Nat.choose_mul (n:=a) ih)
      simp only [Nat.cast_mul] at binom
      have pow : (2:ℤ)^h = 2^(i+1)*2^(h-(i+1)) := by rw [← pow_add, Nat.add_sub_of_le ih]
      unfold obstruction
      calc
        _ = (-1:ℤ)^i*2^h*((a.choose h:ℤ)*h.choose (i+1)) := by ring
        _ = _ := by rw [binom,pow]; ring

/-- For each k, sum the coefficient of C_{m,k} in the branch count. -/
theorem stratum_coefficient (m k : ℕ) (lo : 1 ≤ k) (hi : k ≤ m) :
    (∑ j ∈ range (m-k+1),
      (2:ℤ)^(m-(k+j)) * (-1)^(k+j-1) * obstruction (m-k) j) =
    if k=m then (-1:ℤ)^(m-1) else 0 := by
  calc
    _ = (2:ℤ)^(m-k) * (-1)^(k-1) *
        ∑ j ∈ range (m-k+1), (-1:ℤ)^j * (m-k).choose j := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have jl := mem_range.mp hj
      have e : m-k = m-(k+j)+j := by omega
      unfold obstruction
      rw [show k+j-1=k-1+j by omega, pow_add, show (2:ℤ)^(m-k)=
          2^(m-(k+j))*2^j by rw [← pow_add, ← e]]
      ring
    _ = _ := by
      rw [Int.alternating_sum_range_choose]
      by_cases h : k=m
      · simp [h]
      · simp [h, show m-k ≠ 0 by omega]

def bundle (m r : ℕ) (C : ℕ → ℤ) : ℤ :=
  ∑ k ∈ range r, (4:ℤ)^(r-(k+1))*((m-(k+1)).choose (r-(k+1)):ℤ)^2*C (k+1)

def cone (m r : ℕ) (C : ℕ → ℤ) : ℤ :=
  (-1:ℤ)^(r-1) * ∑ k ∈ range r, obstruction (m-(k+1)) (r-(k+1))*C (k+1)

def openFour : ℕ → ℤ
  | 1 => 8
  | 2 => -568
  | 3 => 8992
  | 4 => -31376
  | _ => 0

theorem four_tables :
    [1,2,3,4].map (fun r => bundle 4 r openFour) = [8,-280,1056,-3984] ∧
    [1,2,3,4].map (fun r => cone 4 r openFour) = [8,520,6816,15600] ∧
    (2:ℤ)^4 + ∑ i ∈ range 4, (2:ℤ)^(3-i)*cone 4 (i+1) openFour = 31392 := by
  norm_num [bundle, cone, obstruction, Finset.sum_range_succ, openFour, Nat.choose]

end SP03
