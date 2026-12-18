module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith

/-! Detect a violation of the closed disk by a negative real coefficient. -/
@[expose] public section
namespace IE27
open Polynomial Finset
open scoped ComplexConjugate
noncomputable section
variable {ι : Type*} [Fintype ι]

def pairPoly (r : ℝ) (w : ℂ) : ℝ[X] :=
  (X + C (r^2 - w.re))^2 + C (w.im^2)

def diskPoly (r : ℝ) (v : ι → ℂ) : ℝ[X] :=
  ∏ k : ι × ι, pairPoly r (v k.1 * conj (v k.2))

private theorem coeffMul {p q : ℝ[X]} (a : ∀ k, 0 ≤ p.coeff k)
    (b : ∀ k, 0 ≤ q.coeff k) (k : ℕ) : 0 ≤ (p*q).coeff k := by
  rw [coeff_mul]
  exact sum_nonneg fun _ _ => mul_nonneg (a _) (b _)

private theorem coeffPair {r : ℝ} {w : ℂ} (h : w.re ≤ r^2) (k : ℕ) :
    0 ≤ (pairPoly r w).coeff k := by
  have s : ∀ n, 0 ≤ (X + C (r^2 - w.re)).coeff n := by
    intro n
    rw [coeff_add,coeff_X,coeff_C]
    exact add_nonneg (by split <;> simp) (by split <;> simp [h])
  rw [pairPoly,pow_two,coeff_add,coeff_C]
  exact add_nonneg (coeffMul s s k) (by split <;> positivity)

theorem diskPoly_iff (v : ι → ℂ) (r : ℝ) (hr : 0 ≤ r) :
    (∀ i, ‖v i‖ ≤ r) ↔ ∀ k, 0 ≤ (diskPoly r v).coeff k := by
  classical
  constructor
  · intro h
    unfold diskPoly
    generalize (univ : Finset (ι × ι)) = s
    induction s using Finset.induction_on with
    | empty =>
      intro k
      rw [prod_empty,coeff_one]
      split <;> simp
    | @insert a s ha ih =>
      rw [prod_insert ha]
      apply coeffMul _ ih
      apply coeffPair
      refine (Complex.re_le_norm _).trans ?_
      rw [Complex.norm_mul,Complex.norm_conj,pow_two]
      exact mul_le_mul (h _) (h _) (norm_nonneg _) hr
  · intro h i
    by_contra! gt
    let t := ‖v i‖^2 - r^2
    have ht : 0 < t := by unfold t; nlinarith
    have nz : diskPoly r v ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro a _
      have e (w : ℂ) : (pairPoly r w).coeff 2 = 1 := by
        rw [pairPoly,pow_two,add_mul,mul_add,mul_add]
        simp only [coeff_add,coeff_mul_C,coeff_C,coeff_mul_X,coeff_X]
        norm_num
      intro p
      have he := e (v a.1 * conj (v a.2))
      rw [p] at he
      simp at he
    have pos : 0 < (diskPoly r v).eval t := by
      rw [eval_eq_sum]
      exact sum_pos (fun k hk => mul_pos
        (lt_of_le_of_ne (h k) (mem_support_iff.mp hk).symm) (pow_pos ht k))
        (support_nonempty.mpr nz)
    have zero : (diskPoly r v).eval t = 0 := by
      rw [diskPoly,eval_prod]
      apply prod_eq_zero (mem_univ (i,i))
      simp only [pairPoly,Complex.mul_conj,Complex.ofReal_re,Complex.ofReal_im,
        Complex.normSq_eq_norm_sq,eval_add,eval_pow,eval_C,eval_X,t]
      ring
    exact pos.ne' zero
end
end IE27
