module
public import Mathlib.Analysis.Matrix.Spectrum
public import TR03.Energy
@[expose] public section
noncomputable section
namespace TR03
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem rankThreeScalar (f : ι → ℝ) (tz : ∑ i, f i = 0)
    (r : #{i | f i ≠ 0} ≤ 3) (i : ι) :
    3*(f i)^2 ≤ 2*∑ j, (f j)^2 := by
  let s := univ.filter fun i => f i ≠ 0
  by_cases z : f i = 0
  · rw [z]
    have := sum_nonneg (s := univ) (fun j _ => sq_nonneg (f j))
    linarith
  have hi : i ∈ s := mem_filter.mpr ⟨mem_univ i,z⟩
  have a : ∑ j ∈ s, f j = 0 := (sum_filter_ne_zero _).trans tz
  have e := add_sum_erase s f hi
  rw [a] at e
  have b := sum_mul_sq_le_sq_mul_sq (s.erase i) (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at b
  have h : ((s.erase i).card:ℝ) ≤ 2 := by
    exact_mod_cast (show (s.erase i).card ≤ 2 by rw [card_erase_of_mem hi]; unfold s; omega)
  have c := b.trans (mul_le_mul_of_nonneg_right h (sum_nonneg fun j _ => sq_nonneg (f j)))
  rw [show ∑ j ∈ s.erase i, f j = - f i by linarith,neg_sq] at c
  have d := add_sum_erase s (fun j => (f j)^2) hi
  have m := sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun j _ _ => sq_nonneg (f j))
  linarith

theorem rankThree (A : Sq ι) (ha : A.IsHermitian) (tz : trace A = 0) (r : A.rank ≤ 3) :
    3 * (∑ i, (∑ j, A i j)^2) ≤
       2 * (Fintype.card ι:ℝ) * ∑ i, ∑ j, (A i j)^2 := by
  let f := ha.eigenvalues
  let U : Sq ι := ha.eigenvectorUnitary
  have L : A = U * diagonal f * Uᵀ := by
    simpa [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial,f,U] using ha.spectral_theorem
  have u : Uᵀ*U = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact ha.eigenvectorUnitary.property.1
  have v : U*Uᵀ = 1 := mul_eq_one_comm.mp u
  have t : ∑ i, f i = 0 := by simpa [ha.trace_eq_sum_eigenvalues,f] using tz
  rw [ha.rank_eq_card_non_zero_eigs,Fintype.card_subtype] at r
  have e : (∑ i, ∑ j, (A i j)^2) = ∑ i, (f i)^2 := by
    have h : Aᵀ = A := by simpa using ha.eq
    calc
      _ = trace (A*Aᵀ) := by simp [Matrix.trace,Matrix.mul_apply,pow_two]
      _ = trace (U*diagonal f *diagonal f*Uᵀ) := by
        rw [h,L,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᵀ,u,Matrix.mul_one]
      _ = _ := by
        rw [trace_mul_cycle,← Matrix.mul_assoc,u,Matrix.one_mul]
        simp [diagonal_mul_diagonal,trace_diagonal,pow_two]
  let x : ι → ℝ := fun _ => 1
  let y := Uᵀ *ᵥ x
  have yy : y ⬝ᵥ y = (Fintype.card ι : ℝ) := by
    unfold y
    rw [dotProduct_mulVec,← mulVec_transpose,transpose_transpose,mulVec_mulVec,v,one_mulVec]
    simp [dotProduct,x]
  have h : (∑ i, (∑ j, A i j)^2) = ∑ i, (f i)^2 * (y i)^2 := by
    let z := diagonal f *ᵥ y
    have m : A *ᵥ x = U *ᵥ z := by rw [L,← mulVec_mulVec,← mulVec_mulVec]
    calc
      _ = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by simp [dotProduct,mulVec,x,pow_two]
      _ = z ⬝ᵥ z := by rw [m,dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,u,one_mulVec]
      _ = _ := by
        unfold dotProduct z
        apply sum_congr rfl
        intro i _
        rw [mulVec_diagonal]
        ring
  rw [h,e,← yy]
  unfold dotProduct
  rw [mul_sum,mul_assoc 2, sum_mul,mul_sum]
  apply sum_le_sum
  intro i _
  have g := mul_le_mul_of_nonneg_right (rankThreeScalar f t r i) (sq_nonneg (y i))
  linarith

/-- Squaring the two-dimensional determinants factors through three columns. -/
theorem linkBound (p : ι → ι → ℝ)
    (f : ∃ c : ℝ, ∃ x y : ι → ℝ, ∀ i j, p i j = c*(x i*y j-y i*x j)^2) :
    3 * (∑ i, (∑ j, p i j)^2) ≤
       2 * (Fintype.card ι:ℝ) * ∑ i, ∑ j, (p i j)^2 := by
  obtain ⟨c,x,y,e⟩ := f
  let A : Sq ι := Matrix.of p
  let B : Matrix ι (Fin 3) ℝ := Matrix.of fun i => ![c*x i^2,c*y i^2,-2*c*x i*y i]
  let D : Matrix (Fin 3) ι ℝ := Matrix.of fun k j => ![y j^2,x j^2,x j*y j] k
  have fac : A = B * D := by
    ext i j
    simp [A,B,D,Matrix.mul_apply,Fin.sum_univ_succ,e]
    ring
  apply rankThree A
  · ext i j
    simp only [A,conjTranspose_apply,of_apply,star_trivial,e]
    ring
  · simp [A,trace,e,mul_comm]
  · rw [fac]
    exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (by simp))

end TR03
