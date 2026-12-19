module
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Tactic.Linarith

/-! Abstract certificate implication for a preconditioned Newton map.
The exact integer computations that supply bounds live outside Lean. -/
@[expose] public section
namespace SP03
open Metric Set Function
open scoped NNReal

variable {V : Type*} [MetricSpace V] [CompleteSpace V]

theorem isolation (T : V → V) (isRoot : V → Prop) (x : V) (r η a b : ℝ)
    (radius : 0 ≤ r) (factor : 0 ≤ a+b*r)
    (self : η + a*r + b*r^2/2 < r) (small : a+b*r < 1)
    (estimate : ∀ y ∈ closedBall x r, dist (T y) x ≤ η + a*r + b*r^2/2)
    (lip : ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
      dist (T y) (T z) ≤ (a+b*r)*dist y z)
    (fixed : ∀ y ∈ closedBall x r, T y = y ↔ isRoot y) :
    ∃! y, y ∈ closedBall x r ∧ isRoot y := by
  have m : MapsTo T (closedBall x r) (closedBall x r) :=
    fun y hy => mem_closedBall.mpr ((estimate y hy).trans self.le)
  let K : ℝ≥0 := ⟨a+b*r,factor⟩
  have c : ContractingWith K (m.restrict T _ _) :=
    ⟨small,lipschitzWith_iff_dist_le_mul.mpr fun y z => lip _ y.property _ z.property⟩
  obtain ⟨y,hy,ey,_⟩ := c.exists_fixedPoint' isClosed_closedBall.isComplete m
    (mem_closedBall_self radius) (edist_ne_top _ _)
  refine ⟨y,⟨hy,(fixed y hy).mp ey⟩,?_⟩
  rintro z ⟨hz,ez⟩
  have e : (⟨z,hz⟩ : closedBall x r) = ⟨y,hy⟩ :=
    c.fixedPoint_unique' (Subtype.ext ((fixed z hz).mpr ez)) (Subtype.ext ey)
  exact congrArg Subtype.val e

omit [CompleteSpace V] in
theorem separated {I : Type*} (x y : I → V) (r : I → ℝ)
    (mem : ∀ i, y i ∈ closedBall (x i) (r i))
    (gap : ∀ i j, i ≠ j → r i+r j < dist (x i) (x j)) : Injective y := by
  intro i j h
  by_contra ne
  have a := mem_closedBall.mp (mem i)
  have b := mem_closedBall.mp (mem j)
  rw [h, dist_comm] at a
  exact (gap i j ne).not_ge ((dist_triangle _ (y j) _).trans (add_le_add a b))

theorem no_kernel {E : Type*} [NormedAddCommGroup E] (B J : E →+ E) (q : ℝ)
    (small : q < 1) (estimate : ∀ h, ‖h-B (J h)‖ ≤ q*‖h‖) : Injective J := by
  intro x y e
  have h := estimate (x-y)
  rw [map_sub, e, sub_self, map_zero, sub_zero] at h
  by_contra ne
  have t := mul_lt_mul_of_pos_right small (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
  rw [one_mul] at t
  exact (not_lt_of_ge h) t
end SP03
