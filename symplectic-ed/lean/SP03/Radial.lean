module
public import SP03.Valuation

/-! Tangent approximation from a two-block factorization.
Only the right factor has to be symplectic. -/
@[expose] public section
namespace SP03
open Matrix

variable {m : ℕ} {F : Type} [Field F]
abbrev Half (m : ℕ) (F : Type) := Matrix (Fin m) (Fin m) F

def halves (P Q : Half m F) : Mat m F := fromBlocks P 0 0 Q
def signH (m : ℕ) (F : Type) [Field F] : Mat m F := halves 1 (-1)

theorem sign_lie : lie (signH m F) := by
  simp [lie, signH, halves, std_blocks, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_add, fromBlocks_zero]

theorem halves_diff (P Q : Half m F) :
    halves P Q - halves P Q * signH m F = halves 0 (Q+Q) := by
  simp [halves, signH, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]

theorem conjugate_lie {R G : Mat m F} (s : Sp R) (l : lie G) :
    ∃ A, lie A ∧ R * A = G * R := by
  let A := -(std m F * Rᵀ * std m F * G * R)
  have h : R * A = G * R := by
    unfold A
    simp only [mul_neg, ← Matrix.mul_assoc, sp_reverse s, std_square, neg_mul, one_mul, neg_neg]
  have e : (R*A)ᵀ * std m F * R + Rᵀ * std m F * (R*A) = 0 := by
    rw [h]
    calc
      _ = Rᵀ * (Gᵀ * std m F + std m F * G) * R := by
        simp only [transpose_mul, add_mul, mul_add, Matrix.mul_assoc]
      _ = 0 := by rw [show Gᵀ * std m F + std m F * G = 0 from l, mul_zero, zero_mul]
  rw [transpose_mul, Matrix.mul_assoc Aᵀ, Matrix.mul_assoc Aᵀ,
    ← Matrix.mul_assoc (Rᵀ * std m F), show Rᵀ * std m F * R = _ from s] at e
  exact ⟨A,e,h⟩

variable [Algebra ℚ F] {B : ℤ → AddSubgroup F} {E : Derivation ℚ F F} {e : F}

theorem entries_mul (laws : OrderLaws B E e) {a b : ℤ} {L R : Mat m F}
    (l : entries (B a) L) (r : entries (B b) R) : entries (B (a+b)) (L*R) := by
  intro i j
  rw [Matrix.mul_apply]
  exact AddSubgroup.sum_mem _ fun k _ => laws.product (l i k) (r k j)

/-- The valuation hypothesis on Q corresponds to the integral reciprocal half. -/
theorem radial_of_blocks (laws : OrderLaws B E e) {L R : Mat m F}
    (P Q : Half m F) (sp : Sp R)
    (l : entries (B 0) L) (r : entries (B 0) R)
    (q : ∀ i j, Q i j ∈ B 0) {s : F} (hs : s ∈ B 1) :
    ∃ A, lie A ∧ entries (B 1)
      (s • (L * halves P Q * R) - (s • (L * halves P Q * R))*A) := by
  obtain ⟨A,ha,h⟩ := conjugate_lie sp (sign_lie (m:=m))
  refine ⟨A,ha,?_⟩
  rw [Matrix.smul_mul, ← smul_sub, Matrix.mul_assoc (L * _) R, h,
    ← Matrix.mul_assoc (L * _), ← sub_mul, Matrix.mul_assoc L, ← mul_sub, halves_diff]
  have hh : entries (B 0) (halves (0 : Half m F) (Q+Q)) := by
    intro i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [halves, AddSubgroup.add_mem _ (q _ _) (q _ _)]
  have hd := entries_mul laws (entries_mul laws l hh) r
  intro i j
  simpa using laws.product hs (hd i j)

end SP03
