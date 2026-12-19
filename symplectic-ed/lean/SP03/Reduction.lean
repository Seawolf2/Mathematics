module
public import SP03.Equations

@[expose] public section
namespace SP03
open Matrix
variable {m : ℕ} {F : Type} [Field F] {K U X : Mat m F}

def denom (K : Mat m F) := 1 + K * K
def numerator (U K : Mat m F) := U - std m F * U * K
def gram (X : Mat m F) := Xᵀ * std m F * X
def quartic (U K : Mat m F) :=
  gram U + (Uᵀ * U) * K + K * (Uᵀ * U) - K * gram U * K =
    denom K * std m F * denom K

theorem cancel_denom (A B : Mat m F) (d : IsUnit (denom K).det)
    (h : A * denom K = B * denom K) : A = B := by
  have e := congrArg (· * (denom K)⁻¹) h
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ d] using e

theorem numerator_normal (X K : Mat m F) :
    numerator (X + std m F * X * K) K = X * denom K := by
  unfold numerator denom
  simp only [mul_add, add_mul, ← Matrix.mul_assoc, std_square, neg_mul, one_mul, mul_one]
  abel

theorem normal_reconstruction (d : IsUnit (denom K).det) :
    U = X + std m F * X * K ↔ X = numerator U K * (denom K)⁻¹ := by
  constructor
  · rintro rfl
    rw [numerator_normal, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ d, mul_one]
  · intro h
    have he : numerator U K = X * denom K := by
      rw [h, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ d, mul_one]
    apply cancel_denom _ _ d
    have hh := congrArg (fun A => A + std m F * A * K) he
    dsimp [numerator, denom] at hh ⊢
    simp only [mul_sub, sub_mul, ← Matrix.mul_assoc, std_square, neg_mul, one_mul] at hh
    calc
      _ = U - std m F * U * K + (std m F * U * K - -(U * K * K)) := by noncomm_ring
      _ = _ := hh.trans (by noncomm_ring)

theorem numerator_gram (k : skew K) :
    gram (numerator U K) =
      gram U + (Uᵀ * U) * K + K * (Uᵀ * U) - K * gram U * K := by
  unfold gram numerator
  simp only [transpose_sub, transpose_mul, show Kᵀ = -K from k, std_transpose,
    mul_neg, neg_mul, neg_neg, sub_mul, mul_sub, ← Matrix.mul_assoc]
  have hs (M : Mat m F) : M * std m F * std m F = -M := by
    rw [Matrix.mul_assoc, std_square, mul_neg, mul_one]
  simp only [hs, neg_mul]
  noncomm_ring

theorem regular_quartic (d : IsUnit (denom K).det) (k : skew K) :
    (Sp X ∧ U = X + std m F * X * K) ↔
      (quartic U K ∧ X = numerator U K * (denom K)⁻¹) := by
  rw [normal_reconstruction d]
  refine and_congr_left fun h => ?_
  have e : numerator U K = X * denom K := by
    rw [h, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ d, mul_one]
  have q : (denom K)ᵀ = denom K := by
    simp [denom, show Kᵀ = -K from k]
  rw [quartic, ← numerator_gram k, e, gram, transpose_mul, q]
  have eq : (denom K * Xᵀ) * std m F * (X * denom K) =
      denom K * (Xᵀ * std m F * X) * denom K := by simp only [Matrix.mul_assoc]
  rw [eq, Sp]
  constructor
  · intro hX
    rw [hX]
  · intro hX
    have hh := congrArg ((denom K)⁻¹ * ·) (cancel_denom _ _ d hX)
    simpa only [← Matrix.mul_assoc (denom K)⁻¹ (denom K), Matrix.nonsing_inv_mul _ d,
      one_mul] using hh

/-- Reconstruction for a linear objective on the transverse symplectic group. -/
theorem linear_reconstruction (d : IsUnit K.det) (k : skew K) :
    (Sp X ∧ U = std m F * X * K) ↔
    (gram U = -(K * std m F * K) ∧ X = -(std m F * U * K⁻¹)) := by
  have t : U = std m F * X * K ↔ X = -(std m F * U * K⁻¹) := by
    constructor
    · rintro rfl
      simp [← Matrix.mul_assoc, Matrix.mul_assoc X K, Matrix.mul_nonsing_inv _ d]
    · intro hx
      rw [hx]
      simp [← Matrix.mul_assoc, Matrix.mul_assoc U K⁻¹, Matrix.nonsing_inv_mul _ d]
  rw [← t]
  refine and_congr_left fun he => ?_
  rw [he, gram, transpose_mul, transpose_mul, std_transpose, show Kᵀ = -K from k,
    mul_neg, neg_mul_neg, Matrix.mul_assoc K (Xᵀ * _), Matrix.mul_assoc Xᵀ,
    std_square, mul_neg, mul_one, mul_neg, neg_mul, neg_inj]
  simp only [Matrix.mul_assoc]
  constructor
  · intro h
    have hh := congrArg (· * K) (show Xᵀ * std m F * X = _ from h)
    simp only [Matrix.mul_assoc] at hh
    rw [hh]
  · intro h
    have hh := congrArg (fun A => K⁻¹ * A * K⁻¹) h
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ d, one_mul] at hh
    simpa only [Sp, Matrix.mul_assoc _ K K⁻¹, Matrix.mul_nonsing_inv _ d, mul_one] using hh

end SP03
