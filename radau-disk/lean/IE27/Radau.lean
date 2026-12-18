module
public import IE27.Elimination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Bridge from the nodal ODE to the signs of the ordered Crout factors. -/
@[expose] public section
namespace IE27
open Polynomial Finset Matrix
noncomputable section
variable {q : ℕ} {x : Fin q → ℝ}

def nodal (x : Fin q → ℝ) : ℝ[X] := ∏ k, (X - C (x k))

lemma splitNode (x : Fin q → ℝ) (k : Fin q) :
    nodal x = (X - C (x k)) * basisNum x k :=
  (mul_prod_erase _ _ (mem_univ k)).symm

lemma nodeDeriv (x : Fin q → ℝ) (k l : Fin q) :
    (derivative (nodal x)).eval (x l) = (basisNum x k).eval (x l) +
      (x l - x k) * (derivative (basisNum x k)).eval (x l) := by
  rw [splitNode x k]
  simp [derivative_mul]

lemma atNode (x : Fin q → ℝ) (k : Fin q) :
    (derivative (nodal x)).eval (x k) = weightDen x k := by
  rw [nodeDeriv x k k,basisValue]; simp

lemma secondNode (x : Fin q → ℝ) (k : Fin q) :
    (derivative (derivative (nodal x))).eval (x k) =
      2 * (derivative (basisNum x k)).eval (x k) := by
  rw [splitNode x k]
  simp [derivative_mul,two_mul]

/-- This is the Radau nodal equation restricted to the nonfinal nodes. -/
def equilibrium (x : Fin q → ℝ) : Prop :=
  ∀ k : Fin q, k.val + 1 < q →
    x k * (derivative (derivative (nodal x))).eval (x k) +
      (derivative (nodal x)).eval (x k) = 0

theorem dualEntry (hx : StrictMono x) (pos : ∀ i, 0 < x i) (ode : equilibrium x)
    (k l : Fin q) (hk : k.val + 1 < q) :
    dual x k l = if k = l then 1/(2*x k) else 1/(x k-x l) := by
  unfold dual
  have w := weight_ne hx l
  split
  next h =>
    subst l
    have e := ode k hk
    rw [secondNode,atNode] at e
    have p := (pos k).ne'
    field_simp
    linarith
  next h =>
    have e := nodeDeriv x k l
    rw [atNode,basisValue,ite_eq_right h] at e
    have p := sub_ne_zero.mpr (hx.injective.ne h)
    field_simp
    linarith

/-- The scaled inverse is specified entrywise except for its final row.
B is the inverse lower factor. -/
theorem radauRows (hx : StrictMono x) (pos : ∀ i, 0 < x i) (ode : equilibrium x)
    (D B U : Matrix (Fin q) (Fin q) ℝ)
    (entries : ∀ k : Fin q, k.val + 1 < q → ∀ l,
      D k l = if k = l then 1/(2*x k) else 1/(x k-x l))
    (low : ∀ i k, i < k → B i k = 0)
    (up : ∀ i k, k < i → U i k = 0) (one : ∀ i, U i i = 1)
    (fac : B * D = U) (i : Fin q) (hi : i.val + 1 < q) :
    (∀ j > i, U i j < 0) ∧ (∑ j, U i j) = 0 := by
  refine stochasticRows hx B U low up one ?_ i hi
  intro a ha l
  rw [← fac,Matrix.mul_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro k _
  by_cases ak : a < k
  · rw [low a k ak,zero_mul,zero_mul]
  · rw [dualEntry hx pos ode k l (by omega),entries k (by omega)]
end
end IE27
