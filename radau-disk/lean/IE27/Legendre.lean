module
public import IE27.Radau
public import Mathlib.Tactic.LinearCombination

/-! The shifted Legendre recurrence implies the exact equilibrium needed
in the unordered arithmetic of the differentiation matrix. -/
@[expose] public section
noncomputable section
namespace IE27
open Polynomial Matrix

def leg : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 2*X-1
  | n+2 => C ((n+2:ℝ)⁻¹) *
      ((2*(n+1:ℝ[X])+1)*(2*X-1)*leg (n+1) - (n+1:ℝ[X])*leg n)

lemma recurrence (n : ℕ) :
    (n+2:ℝ[X]) * leg (n+2) =
      (2*(n+1:ℝ[X])+1)*(2*X-1)*leg (n+1) - (n+1:ℝ[X])*leg n := by
  have h : (n+2:ℝ[X]) * C ((n+2:ℝ)⁻¹) = 1 := by
    have a : C (n+2:ℝ) = (n+2:ℝ[X]) := by simp [map_ofNat]
    rw [← a, ← map_mul, mul_inv_cancel₀ (by positivity),map_one]
  rw [leg,← mul_assoc,h,one_mul]

theorem coupled (n : ℕ) :
    X * (derivative (leg (n+1)) - derivative (leg n)) =
      (n+1:ℝ[X]) * (leg (n+1) + leg n) ∧
    (X-1) * (derivative (leg (n+1)) + derivative (leg n)) =
      (n+1:ℝ[X]) * (leg (n+1) - leg n) := by
  induction n with
  | zero => constructor <;> simp [leg,derivative_mul] <;> ring
  | succ n ih =>
    obtain ⟨a,b⟩ := ih
    have c := recurrence n
    have d := congrArg derivative c
    simp only [derivative_add,derivative_sub,derivative_mul,derivative_X,
      derivative_ofNat,derivative_one,derivative_natCast,zero_mul,mul_one,zero_add,add_zero,sub_zero] at d
    have nz : (n+2:ℝ[X]) ≠ 0 := by
      have k : C (n+2:ℝ) = (n+2:ℝ[X]) := by simp [map_ofNat]
      rw [← k]; exact C_ne_zero.mpr (by positivity)
    simp only [Nat.cast_succ]
    constructor
    · apply mul_left_cancel₀ nz
      linear_combination X*d - (n+2:ℝ[X])*c + ((2*(n+1:ℝ[X])+1)*(X-1)+(n+1:ℝ[X]))*a +
        (2*(n+1:ℝ[X])+1)*X*b
    · apply mul_left_cancel₀ nz
      linear_combination (X-1)*d - (n+2:ℝ[X])*c + (2*(n+1:ℝ[X])+1)*(X-1)*a +
        ((2*(n+1:ℝ[X])+1)*X-(n+1:ℝ[X]))*b

/-- Nodes are supplied via a complete factorization of the Legendre difference. -/
theorem legendreEquilibrium {q : ℕ} (hq : 1 ≤ q) {x : Fin q → ℝ}
    (endpt : ∀ i : Fin q, i.val + 1 < q → x i < 1)
    {a : ℝ} (ha : a ≠ 0) (roots : leg q - leg (q-1) = C a * nodal x) :
    equilibrium x := by
  cases q with
  | zero => omega
  | succ n =>
    rw [Nat.succ_sub_one] at roots
    obtain ⟨h,k⟩ := coupled n
    rw [← derivative_sub,roots,derivative_C_mul] at h
    have dh := congrArg derivative h
    simp only [derivative_mul,derivative_add,derivative_X,derivative_C,derivative_natCast,
      derivative_one,zero_mul,zero_add,add_zero,one_mul] at dh
    rw [roots] at k
    intro i hi
    have e := congrArg (eval (x i)) dh
    have f := congrArg (eval (x i)) k
    have j : (nodal x).eval (x i) = 0 := by rw [splitNode x i]; simp
    simp only [eval_add,eval_sub,eval_mul,eval_one,eval_X,eval_C,j,mul_zero] at e f
    have z := (mul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr (endpt i hi).ne)
    rw [z,mul_zero] at e
    exact (mul_eq_zero.mp (show
      (x i * (derivative (derivative (nodal x))).eval (x i) +
        (derivative (nodal x)).eval (x i)) * a = 0 from by linarith)).resolve_right ha

/-- Direct row assertion with the Legendre nodes specified by factorization.
The last differential row is immaterial for this statement. -/
theorem legendreRows {q : ℕ} (hq : 2 ≤ q) {x : Fin q → ℝ}
    (hx : StrictMono x) (pos : ∀ i, 0 < x i)
    (endpt : ∀ i : Fin q, i.val + 1 < q → x i < 1)
    {a : ℝ} (ha : a ≠ 0) (roots : leg q - leg (q-1) = C a * nodal x)
    (D B U : Matrix (Fin q) (Fin q) ℝ)
    (entries : ∀ k : Fin q, k.val + 1 < q → ∀ l,
      D k l = if k = l then 1/(2*x k) else 1/(x k-x l))
    (low : ∀ i k, i < k → B i k = 0)
    (up : ∀ i k, k < i → U i k = 0) (one : ∀ i, U i i = 1)
    (fac : B * D = U) (i : Fin q) (hi : i.val + 1 < q) :
    (∀ j > i, U i j < 0) ∧ (∑ j, U i j) = 0 :=
  radauRows hx pos (legendreEquilibrium (by omega) endpt ha roots)
    D B U entries low up one fac i hi

end IE27
