module
public import SP03.Radial
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

/-! The transverse square-root count, in a symplectic eigenbasis. -/
@[expose] public section
open Matrix
namespace SP03
variable {m : ℕ} {F : Type} [Field F] [CharZero F]

def paired (v : Fin m → F) : Mat m F := halves (diagonal v) (diagonal v)
def squareData (v : Fin m → F) := paired (fun i => v i ^ 2)
def isPlaneRoot (v : Fin m → F) (A : Mat m F) :=
  Aᵀ * std m F = std m F * A ∧ A * A = squareData v

omit [CharZero F] in
theorem central_diagonal (d : Fin m → F) (simple : Function.Injective d)
    (A : Half m F) (h : A * diagonal d = diagonal d * A) :
    A = diagonal fun i => A i i := by
  ext i j
  by_cases e : i=j
  · simp [e]
  have t := congrArg (fun M => M i j) h
  rw [mul_diagonal, diagonal_mul, _root_.mul_comm] at t
  rw [diagonal_apply_ne _ e]
  by_contra ne
  exact e (simple (mul_right_cancel₀ ne t.symm))

theorem skew_diag_zero (M : Half m F)
    (d : M = diagonal fun i => M i i) (s : Mᵀ = -M) : M = 0 := by
  have v (i : Fin m) : M i i = 0 := by
    have e := congrArg (fun A => A i i) s
    simp only [transpose_apply] at e
    exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp e)
  simpa only [v, diagonal_zero] using d

theorem classify (v : Fin m → F)
    (simple : Function.Injective fun i => v i ^ 2)
    (A : Mat m F) (h : isPlaneRoot v A) :
    ∃ w : Fin m → F, A = paired w ∧ ∀ i, w i ^ 2 = v i ^ 2 := by
  obtain ⟨h1,h2⟩ := h
  have c : A * squareData v = squareData v * A := by rw [← h2, Matrix.mul_assoc]
  rw [← fromBlocks_toBlocks A] at c h1
  simp only [squareData, paired, halves, fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, fromBlocks_inj] at c
  simp [std_blocks, fromBlocks_transpose, fromBlocks_multiply] at h1
  obtain ⟨c1,c2,c3,_⟩ := c
  have a := central_diagonal _ simple _ c1
  have b := central_diagonal _ simple _ c2
  have g := central_diagonal _ simple _ c3
  have z : A.toBlocks₁₂ = 0 := skew_diag_zero _ b (by grind)
  have t : A.toBlocks₂₁ = 0 := skew_diag_zero _ g (by grind)
  let w := fun i => A.toBlocks₁₁ i i
  have eq : A = paired w := by
    have f : A.toBlocks₂₂ = A.toBlocks₁₁ᵀ := by grind
    calc
      _ = _ := (fromBlocks_toBlocks A).symm
      _ = paired w := by
        unfold paired halves w
        rw [z,t,f]
        conv => lhs; arg 1; rw [a]
        conv => lhs; arg 4; rw [a,diagonal_transpose]
  refine ⟨w,eq,?_⟩
  rw [eq] at h2
  simp [squareData, paired, halves, diagonal_mul_diagonal] at h2
  intro i
  rw [sq, h2 i]

def signed (v : Fin m → F) (b : Fin m → Bool) (i : Fin m) : F :=
  if b i then v i else -v i

theorem plane_count (v : Fin m → F)
    (simple : Function.Injective fun i => v i ^ 2) (nz : ∀ i, v i ≠ 0) :
    Nonempty ({A : Mat m F // isPlaneRoot v A} ≃ Fin (2^m)) := by
  let φ : (Fin m → Bool) → {A : Mat m F // isPlaneRoot v A} := fun b =>
    ⟨paired (signed v b),by
      have h : (fun i => signed v b i * signed v b i) = (fun i => v i ^ 2) := by
        funext i
        unfold signed
        split <;> simp [sq]
      constructor
      · simp only [paired, halves, std_blocks, fromBlocks_transpose, diagonal_transpose,
          transpose_zero, fromBlocks_multiply]
        simp
      · simp [squareData, paired, halves, diagonal_mul_diagonal]
        exact fun i => congrFun h i⟩
  have inj : Function.Injective φ := by
    intro a b e
    funext i
    have he := congrArg (fun M => M.val (Sum.inl i) (Sum.inl i)) e
    simp [φ, paired, halves] at he
    have h : v i ≠ -v i := fun eq => nz i (add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp eq))
    unfold signed at he
    grind
  have sur : Function.Surjective φ := by
    rintro ⟨A,h⟩
    obtain ⟨w,hw,h2⟩ := classify v simple A h
    classical
    let b := fun i => decide (w i = v i)
    have e : signed v b = w := by
      funext i
      simp only [signed,b,decide_eq_true_eq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h2 i) with g|g
      · simp [g]
      · split <;> grind
    refine ⟨b,Subtype.ext ?_⟩
    change paired (signed v b) = A
    rw [e,hw]
  have card : Fintype.card (Fin m → Bool) = 2^m := by simp
  exact ⟨(Equiv.ofBijective φ ⟨inj,sur⟩).symm.trans (Fintype.equivFinOfCardEq card)⟩

end SP03
