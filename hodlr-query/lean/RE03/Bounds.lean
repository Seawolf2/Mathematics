module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Deterministic inequalities for recursive refreshing and split covariance selection. -/
@[expose] public section
noncomputable section
namespace RE03

def potential (k x : ℝ) := if x ≤ k then x^2 else 2*k*x - k^2

theorem split_mass {k x y : ℝ} (_hk : 0 ≤ k) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    potential k x + potential k y + min k x * min k y ≤ potential k (x+y) := by
  unfold potential
  by_cases a : x ≤ k
  · rw [ite_eq_left a, min_eq_right a]
    by_cases b : y ≤ k
    · rw [ite_eq_left b, min_eq_right b]
      split
      · nlinarith
      · have u : 0 ≤ x+y-k := by linarith
        nlinarith [mul_le_mul (show x+y-k ≤ x by linarith)
          (show x+y-k ≤ y by linarith) u hx]
    · rw [ite_eq_right b, min_eq_left (le_of_not_ge b), ite_eq_right (by linarith : ¬ x+y ≤ k)]
      nlinarith
  · rw [ite_eq_right a, min_eq_left (le_of_not_ge a), ite_eq_right (by linarith : ¬ x+y ≤ k)]
    by_cases b : y ≤ k
    · rw [ite_eq_left b, min_eq_right b]
      nlinarith
    · rw [ite_eq_right b, min_eq_left (le_of_not_ge b)]
      linarith

/-- At a spectral threshold a leaf carries the combined left and right diagonal mass. -/
inductive MassTree where
  | leaf (mass : ℝ) (pos : 0 ≤ mass)
  | fork (l r : MassTree)

namespace MassTree
def mass : MassTree → ℝ
  | leaf x _ => x
  | fork l r => l.mass + r.mass

def charge (k : ℝ) : MassTree → ℝ
  | leaf _ _ => 0
  | fork l r => charge k l + charge k r + min k l.mass * min k r.mass

theorem mass_nonneg (t : MassTree) : 0 ≤ t.mass := by
  induction t with
  | leaf _ h => exact h
  | fork _ _ a b => exact add_nonneg a b

theorem telescope {k : ℝ} (hk : 0 ≤ k) (t : MassTree) : charge k t ≤ potential k t.mass := by
  induction t with
  | leaf x h =>
    change 0 ≤ potential k x
    unfold potential
    by_cases g : x ≤ k
    · rw [ite_eq_left g]; positivity
    · rw [ite_eq_right g]; nlinarith
  | fork l r a b =>
    simp only [charge, mass]
    linarith [split_mass hk l.mass_nonneg r.mass_nonneg]

theorem budget {k : ℝ} (hk : 0 ≤ k) (t : MassTree) : charge k t ≤ 2*k*t.mass := by
  apply (telescope hk t).trans
  unfold potential
  have := t.mass_nonneg
  split <;> nlinarith
end MassTree

/-- Rank-truncated covariance trace at a single eigenvalue threshold, after multiplying by k. -/
theorem kyFan_layer {x y k r z : ℝ} (hk : 0 ≤ k) (hr : k ≤ r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (xr : x ≤ r) (yr : y ≤ r)
    (htr : z ≤ x*y) (hcap : z ≤ 2*k*r) :
    k*z ≤ 2*r*(min k x * min k y) := by
  have h : k*z ≤ k*(x*y) := mul_le_mul_of_nonneg_left htr hk
  rcases le_total k x with a|a <;> rcases le_total k y with b|b
  · rw [min_eq_left a, min_eq_left b]
    nlinarith [mul_le_mul_of_nonneg_left hcap hk]
  · rw [min_eq_left a, min_eq_right b]
    nlinarith [mul_nonneg (sub_nonneg.mpr xr) (mul_nonneg hk hy), mul_nonneg
      (mul_nonneg (hk.trans hr) hk) hy]
  · rw [min_eq_right a, min_eq_left b]
    nlinarith [mul_nonneg (sub_nonneg.mpr yr) (mul_nonneg hk hx), mul_nonneg
      (mul_nonneg (hk.trans hr) hk) hx]
  · rw [min_eq_right a, min_eq_right b]
    nlinarith [mul_nonneg (show 0 ≤ 2*r-k by linarith) (mul_nonneg hx hy)]

/-- The quadratic loss when one coefficient is divided between the two oracle directions. -/
theorem harmonic_identity {a b u v : ℝ} (h : (a+b)*v = b) :
    a*u^2 + b*(1-u)^2 = a*v^2 + b*(1-v)^2 + (a+b)*(u-v)^2 := by
  linear_combination 2 * (u - v) * h

/-- The two children run in sequence. The second sees the first child's residual. -/
inductive Refresh : ℕ → ℕ → ℝ → ℝ → ℝ → Prop where
  | base {o n e} (ho : 0 ≤ o) (hn : 0 ≤ n) (he : e ≤ 4*o+n) :
      Refresh 0 1 o n e
  | combine {d h j : ℕ} {a b n x y e : ℝ}
      (left : Refresh d h a n x) (right : Refresh d j b (n+x) y)
      (he : e ≤ 2*(a+b) + (x+y+n)/8) :
      Refresh (d+1) (h+j) (a+b) n e
  | lift {d h o n e} (sub : Refresh d h o n e) : Refresh (d+1) h o n e

theorem refresh_risk {d h : ℕ} {o n e : ℝ} (s : Refresh d h o n e) :
    0 ≤ o ∧ 0 ≤ n ∧ e ≤ 4*o+n := by
  induction s with
  | base ho hn he => exact ⟨ho, hn, he⟩
  | lift _ ih => exact ih
  | combine _ _ he a b => exact ⟨add_nonneg a.1 b.1, a.2.1, by
      linarith [a.1, a.2.1, b.1, a.2.2, b.2.2]⟩

theorem refresh_budget (c d h j : ℕ) :
    c*h*(d+1) + c*j*(d+1) + c*(h+j) = c*(h+j)*(d+2) := by ring

/-- Progress for a retained covariance hypothesis after a failed test. -/
theorem progress {value next trace tested score optimum δ : ℝ}
    (hmin : trace ≤ value + δ) (hgap : tested - optimum ≤ trace - next)
    (hkeep : score ≤ 2*tested + δ) :
    score ≤ 2*(value-next) + 2*optimum + 3*δ := by linarith

/-- The tests telescope without taking an independence assumption between rounds. -/
theorem selection_bound (v score : ℕ → ℝ) (B δ : ℝ) (t : ℕ)
    (step : ∀ i < t, score i ≤ 2*(v i - v (i+1)) + 2*B + 3*δ) :
    ∑ i ∈ Finset.range t, score i ≤ 2*(v 0 - v t) + t*(2*B + 3*δ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith [step t (Nat.lt_succ_self t), ih (fun i hi => step i (Nat.lt_succ_of_lt hi))]

end RE03
