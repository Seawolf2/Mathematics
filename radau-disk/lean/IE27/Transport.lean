module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Drift and correlation bounds for positive triangular kernels. -/
@[expose] public section
namespace IE27
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {P : Matrix ι ι ℝ} {s f g a : ι → ℝ}

omit [DecidableEq ι] in
private theorem monotoneVec (hp : ∀ i j, 0 ≤ P i j)
    (le : f ≤ g) : P *ᵥ f ≤ P *ᵥ g := by
  intro i
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le j) (hp i j)

private theorem drift (hp : ∀ i j, 0 ≤ P i j)
    (hg : P *ᵥ g ≤ g) (m : ℕ) : (P^m) *ᵥ g ≤ g := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',← mulVec_mulVec]
    exact (monotoneVec hp ih).trans hg

/-- A column balance law gives a bound on the total displacement at every time. -/
theorem transport (hp : ∀ i j, 0 ≤ P i j)
    (balance : s - s ᵥ* P = fun _ => 1) (hg : P *ᵥ g ≤ g) (m : ℕ) :
    s ⬝ᵥ (g - (P^m) *ᵥ g) ≤ m * ∑ i, g i := by
  induction m with
  | zero => simp
  | succ n ih =>
    have b := congrArg (fun v : ι → ℝ => v ⬝ᵥ (P^n) *ᵥ g) balance
    change (s - s ᵥ* P) ⬝ᵥ _ = _ at b
    rw [sub_dotProduct, ← dotProduct_mulVec, mulVec_mulVec, ← pow_succ'] at b
    simp only [dotProduct,one_mul] at b
    rw [dotProduct_sub] at ih ⊢
    rw [Nat.cast_succ,add_mul,one_mul]
    have h := sum_le_sum (s := univ) (fun i _ => drift hp hg n i)
    unfold dotProduct at ih ⊢
    linarith

/-- Use a nonnegative test functional a. For the stage problem a_i = v_i² f_i.
The hypotheses encode a one-sided Lipschitz bound and a bulk weight bound. -/
theorem powerCorrelation (hp : ∀ i j, 0 ≤ P i j)
    (balance : s - s ᵥ* P = fun _ => 1) (hg : P *ᵥ g ≤ g)
    {D M : ℝ} (hd : 0 ≤ D) (hm : 0 ≤ M)
    (ha : ∀ i, 0 ≤ a i) (maj : ∀ i, a i ≤ M * s i)
    (lip : P *ᵥ (D • g - f) ≤ D • g - f) (m : ℕ) :
    a ⬝ᵥ f - D * M * (m * ∑ i, g i) ≤ a ⬝ᵥ (P^m) *ᵥ f := by
  have v := drift hp lip m
  rw [mulVec_sub,mulVec_smul] at v
  have h : a ⬝ᵥ (f - (P^m) *ᵥ f) ≤ D * M * (s ⬝ᵥ (g - (P^m) *ᵥ g)) := by
    unfold dotProduct
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have vi := v i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at vi
    simp only [Pi.sub_apply]
    calc
      _ ≤ a i * (D * (g i - ((P^m) *ᵥ g) i)) := by
        apply mul_le_mul_of_nonneg_left _ (ha i)
        linarith
      _ ≤ (M * s i) * (D * (g i - ((P^m) *ᵥ g) i)) :=
        mul_le_mul_of_nonneg_right (maj i) (mul_nonneg hd (sub_nonneg.mpr (drift hp hg m i)))
      _ = _ := by ring
  rw [dotProduct_sub] at h
  linarith [h.trans (mul_le_mul_of_nonneg_left (transport hp balance hg m) (mul_nonneg hd hm))]

end IE27
