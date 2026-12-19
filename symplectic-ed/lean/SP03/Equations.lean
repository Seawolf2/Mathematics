module
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Tactic.NoncommRing

/-! SP-03 uses ordinary transpose throughout. -/
@[expose] public section
namespace SP03
open Matrix

abbrev Idx (m : ℕ) := Fin m ⊕ Fin m
abbrev Mat (m : ℕ) (F : Type) := Matrix (Idx m) (Idx m) F
abbrev RealMat (m : ℕ) := Mat m ℝ
abbrev ComplexMat (m : ℕ) := Mat m ℂ

variable {m : ℕ} {F : Type} [Field F]

def std (m : ℕ) (F : Type) [Field F] : Mat m F := -Matrix.J (Fin m) F

theorem std_blocks : std m F = Matrix.fromBlocks 0 1 (-1) 0 := by
  simp [std, Matrix.J, Matrix.fromBlocks_neg]

@[simp] theorem std_transpose : (std m F)ᵀ = -std m F := by simp [std]
@[simp] theorem std_square : std m F * std m F = -1 := by
  simp [std, Matrix.J_squared]

def pairing (A B : Mat m F) : F := (Aᵀ * B).trace
def Sp (X : Mat m F) := Xᵀ * std m F * X = std m F
def lie (H : Mat m F) := Hᵀ * std m F + std m F * H = 0
def skew (K : Mat m F) := Kᵀ = -K
def critical (U X : Mat m F) :=
  Sp X ∧ ∀ H, lie H → pairing (U-X) (X*H) = 0
def residual (U X : Mat m F) := (U-X)ᵀ * X * std m F

/-- Principal-open version of the generic count. The polynomial has a witness
where it does not vanish, and the claim applies on its entire nonzero locus. -/
def GenericCount (m d : ℕ) : Prop :=
  ∃ p : MvPolynomial (Idx m × Idx m) ℂ,
    (∃ u : ComplexMat m, MvPolynomial.eval (fun i => u i.1 i.2) p ≠ 0) ∧
    ∀ U : ComplexMat m, MvPolynomial.eval (fun i => U i.1 i.2) p ≠ 0 →
      Nonempty ({X // critical U X} ≃ Fin d)

variable {X U H K A : Mat m F}

theorem lie_iff : lie H ↔ ∃ Z : Mat m F, Zᵀ = Z ∧ H = std m F * Z := by
  constructor
  · intro h
    refine ⟨-(std m F * H), ?_, ?_⟩
    · simpa using eq_neg_of_add_eq_zero_left h
    · simp [← Matrix.mul_assoc]
  · rintro ⟨Z, hZ, rfl⟩
    rw [lie, transpose_mul, hZ, std_transpose, mul_neg, neg_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (std m F) (std m F), std_square]
    simp

theorem trace_test [CharZero F] :
    (∀ Z : Mat m F, Zᵀ = Z → (A*Z).trace = 0) ↔ skew A := by
  constructor
  · intro h
    ext i j
    have t := h (single i j 1 + single j i 1) (by simp [add_comm])
    rw [trace_mul_comm, add_mul, trace_add, trace_single_mul, trace_single_mul,
      one_smul, one_smul] at t
    exact eq_neg_of_add_eq_zero_left t
  · intro h Z hZ
    have t := trace_transpose_mul A Z
    rw [show Aᵀ = -A from h, hZ, neg_mul, trace_neg] at t
    exact add_self_eq_zero.mp (by simpa only [t] using neg_add_cancel (A*Z).trace)

theorem polynomial_system [CharZero F] :
    critical U X ↔ Sp X ∧ skew (residual U X) := by
  simp only [critical, lie_iff, forall_exists_index, and_imp,
    pairing, residual, ← Matrix.mul_assoc, ← trace_test]
  refine and_congr_right fun _ => ⟨fun h Z z => ?_, fun h H Z z e => ?_⟩
  · rw [Matrix.mul_assoc _ (std m F) Z]
    exact h _ Z z rfl
  · subst H
    rw [← Matrix.mul_assoc]
    exact h _ z

theorem sp_reverse (h : Sp X) : X * std m F * Xᵀ = std m F := by
  have t : (-(std m F * Xᵀ)) * (std m F * X) = 1 := by
    simp only [neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, show Xᵀ * std m F * X = _ from h,
      std_square, neg_neg]
  have r := mul_eq_one_comm.mp t
  have e := congrArg (fun M => -(std m F) * M) r
  simpa [← Matrix.mul_assoc] using e

theorem multiplier_extract (h : Sp X) (e : U = X + std m F * X * K) (k : skew K) :
    residual U X = -K := by
  rw [residual, e, add_sub_cancel_left, transpose_mul, transpose_mul, std_transpose,
    show Kᵀ = -K from k, mul_neg, neg_mul_neg]
  rw [Matrix.mul_assoc K, show Xᵀ * std m F * X = _ from h, Matrix.mul_assoc, std_square]
  simp

theorem normal_iff [CharZero F] :
    critical U X ↔ Sp X ∧ ∃! S, skew S ∧ U = X + std m F * X * S := by
  rw [polynomial_system]
  refine and_congr_right fun h => ?_
  constructor
  · intro k
    refine ⟨-residual U X, ⟨by simp [skew, show (residual U X)ᵀ = _ from k], ?_⟩, ?_⟩
    · rw [← show (residual U X)ᵀ = -residual U X from k]
      rw [residual, transpose_mul, transpose_mul, transpose_transpose, std_transpose,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_neg, neg_mul,
        Matrix.mul_assoc (std m F) X (std m F), Matrix.mul_assoc (std m F) _ Xᵀ,
        sp_reverse h, std_square, neg_neg, one_mul, add_sub_cancel]
    · rintro S ⟨kS, e⟩
      rw [multiplier_extract h e kS, neg_neg]
  · rintro ⟨S,⟨kS,e⟩,_⟩
    rw [multiplier_extract h e kS]
    simp [skew, show Sᵀ = _ from kS]

end SP03
