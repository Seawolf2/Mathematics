module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Linarith

/-! Polynomial certificates for the whole positive real shift ray. -/
noncomputable section
@[expose] public section
namespace IE27
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- This check works even if K is singular. -/
theorem minorant {K R : A} (hk : 0 ≤ K) (hr : star R * K * R ≤ 1) :
    K * R * star (K * R) ≤ K := by
  have sk : star K = K := (IsSelfAdjoint.of_nonneg hk).star_eq
  have h := add_nonneg (star_left_conjugate_nonneg hk (1 - R * star R * K))
    (star_right_conjugate_nonneg (sub_nonneg.mpr hr) (K * R))
  apply sub_nonneg.mp
  convert h using 1
  simp only [star_sub, star_mul, star_one, star_star, sk]
  noncomm_ring

/-- K R is a self-adjoint minorant of the square root when positive. -/
theorem rootCheck {K R L : A} (hk : 0 ≤ K) (hr : star R * K * R ≤ 1)
    (hy : 0 ≤ K * R) (hl : 0 ≤ L + star L + (K * R + K * R)) :
    0 ≤ L + star L + (CFC.sqrt K + CFC.sqrt K) := by
  have m := minorant hk hr
  rw [(IsSelfAdjoint.of_nonneg hy).star_eq, ← sq] at m
  have s := CFC.sqrt_le_sqrt _ _ m
  rw [CFC.sqrt_sq _ hy] at s
  exact hl.trans (add_le_add le_rfl (add_le_add s s))

/-- Allow a nonsymmetric minorant. In this form we need no matrix square root. -/
theorem gramRay {F L R : A}
    (hr : star R * (L * star L - F * star F) * R ≤ 1)
    (hl : 0 ≤ L + star L + ((L * star L - F * star F) * R +
      star ((L * star L - F * star F) * R)))
    (hk : 0 ≤ L * star L - F * star F)
    {t : ℝ} (ht : 0 ≤ t) :
    F * star F ≤ (L + t • (1 : A)) * star (L + t • (1 : A)) := by
  let Y := (L * star L - F * star F) * R
  have h := add_nonneg (sub_nonneg.mpr (minorant hk hr))
    (add_nonneg (mul_star_self_nonneg (t • (1 : A) - Y)) (smul_nonneg ht hl))
  apply sub_nonneg.mp
  convert h using 1
  simp only [star_add, star_sub, star_smul, star_trivial, star_one, sub_mul,
    add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_add, smul_sub, Y, star_mul, star_star]
  abel

/-- The normalized perturbation N has norm at most one. P is a left inverse
of the shifted lower factor. -/
theorem normRay {L N R P : A} (hn : ‖N‖ ≤ 1)
    (hr : star R * (L * star L - L * N * star (L * N)) * R ≤ 1)
    (hl : 0 ≤ L + star L + ((L * star L - L * N * star (L * N)) * R +
      star ((L * star L - L * N * star (L * N)) * R)))
    {t : ℝ} (ht : 0 ≤ t) (hp : P * (L + t • (1 : A)) = 1) :
    ‖P * (L * N)‖ ≤ 1 := by
  have a : N * star N ≤ 1 := by
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (mul_star_self_nonneg _)).mp
    rw [CStarRing.norm_self_mul_star]
    nlinarith [norm_nonneg N]
  have k := star_right_conjugate_nonneg (sub_nonneg.mpr a) L
  rw [mul_sub, mul_one, sub_mul, ← mul_assoc L N (star N),
    mul_assoc (L * N) (star N), ← star_mul] at k
  have h := star_right_conjugate_nonneg (sub_nonneg.mpr (gramRay hr hl k ht)) P
  rw [mul_sub, sub_mul, ← mul_assoc, mul_assoc (P * _), ← star_mul, hp,
    star_one, one_mul, ← mul_assoc, mul_assoc (P * _), ← star_mul] at h
  have z := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (mul_star_self_nonneg _)).mpr
    (sub_nonneg.mp h)
  rw [CStarRing.norm_self_mul_star] at z
  nlinarith

end IE27

namespace IE27
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Specialization to the complex Euclidean stage space. N is normalized by r. -/
theorem spectralRay {L N R P : Matrix ι ι ℂ} (hn : ‖N‖ ≤ 1)
    (hr : star R * (L * star L - L * N * star (L * N)) * R ≤ 1)
    (hl : 0 ≤ L + star L + ((L * star L - L * N * star (L * N)) * R +
      star ((L * star L - L * N * star (L * N)) * R)))
    {t : ℝ} (ht : 0 ≤ t) (hp : P * (L + t • (1 : Matrix ι ι ℂ)) = 1)
    {z : ℂ} (hz : z ∈ spectrum ℂ (P * (L * N))) : ‖z‖ ≤ 1 :=
  (spectrum.norm_le_norm_of_mem hz).trans (normRay hn hr hl ht hp)
end IE27
