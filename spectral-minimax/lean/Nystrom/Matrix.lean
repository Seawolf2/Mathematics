module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace Nystrom
open Matrix

abbrev Idx := Fin 4
abbrev Mat := Matrix Idx Idx ℝ
abbrev Pair := Fin 2 → Idx

def Orthogonal (Q : Mat) := Q * Qᵀ = 1
def diagSpec (t : ℝ) : Mat := diagonal ![1,1,t,t]
def kernel (t : ℝ) (Q : Mat) := Qᵀ * diagSpec t * Q
def Prescribed (t : ℝ) (K : Mat) := ∃ Q, Orthogonal Q ∧ K = kernel t Q
def SPD (K : Mat) := K.PosDef
def Plane (P : Mat) := Pᵀ = P ∧ P * P = P ∧ trace P = 2
def projector (Q : Mat) : Mat := Qᵀ * diagonal ![0,0,1,1] * Q

def pick (i j : Idx) : Pair := ![i,j]
def block (K : Mat) (i j : Idx) := K.submatrix (pick i j) (pick i j)
def approx (K : Mat) (i j : Idx) :=
  K.submatrix id (pick i j) * (block K i j)⁻¹ * K.submatrix (pick i j) id
def err (K : Mat) (i j : Idx) := trace (K - approx K i j)
def best (K : Mat) :=
  min (min (err K 0 1) (err K 2 3))
    (min (min (err K 0 2) (err K 1 3)) (min (err K 0 3) (err K 1 2)))

theorem best_iff {K : Mat} {z : ℝ} : z ≤ best K ↔
    (z ≤ err K 0 1 ∧ z ≤ err K 2 3) ∧ (z ≤ err K 0 2 ∧ z ≤ err K 1 3) ∧
    (z ≤ err K 0 3 ∧ z ≤ err K 1 2) := by simp only [best, le_min_iff]

variable {Q K : Mat} {t : ℝ} {i j k l : Idx}

theorem reverse_ortho (ho : Orthogonal Q) : Qᵀ * Q = 1 := mul_eq_one_comm.mp ho

theorem positive (ht : 1 < t) (ho : Orthogonal Q) : (kernel t Q).PosDef := by
  have hd : (diagSpec t).PosDef := by
    apply PosDef.diagonal
    intro i
    fin_cases i <;> norm_num <;> linarith
  have hu : IsUnit Q := ⟨⟨Q,Qᵀ,ho,reverse_ortho ho⟩,rfl⟩
  simpa [kernel] using hd.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hu)

theorem spd_of_prescribed (ht : 1 < t) (hp : Prescribed t K) : SPD K := by
  obtain ⟨Q,ho,rfl⟩ := hp
  exact positive ht ho

theorem inj_pick (hne : i ≠ j) : Function.Injective (pick i j) := by
  intro x y
  fin_cases x <;> fin_cases y <;> simp [pick,hne,hne.symm]

theorem block_pos (hk : K.PosDef) (hne : i ≠ j) : (block K i j).PosDef :=
  hk.submatrix (inj_pick hne)

theorem units (hk : K.PosDef) (hne : i ≠ j) :
    IsUnit (block K i j) ∧ IsUnit (block K⁻¹ i j) :=
  ⟨(block_pos hk hne).isUnit,(block_pos hk.inv hne).isUnit⟩

theorem plane_of_ortho (ho : Orthogonal Q) : Plane (projector Q) := by
  unfold Plane projector
  change Q * Qᵀ = 1 at ho
  refine ⟨by simp [Matrix.mul_assoc], ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Q, ho, Matrix.mul_one,
      Matrix.mul_assoc Qᵀ (diagonal _) (diagonal _), diagonal_mul_diagonal]
    congr 3
    funext i
    fin_cases i <;> norm_num
  · rw [trace_mul_cycle, ho, Matrix.one_mul, trace_diagonal]
    norm_num [Fin.sum_univ_succ]

theorem affine (ho : Orthogonal Q) (t : ℝ) :
    kernel t Q = 1 + (t-1) • projector Q := by
  have e : diagSpec t = (1 : Mat) + (t-1) • (diagonal ![0,0,1,1] : Mat) := by
    ext i j
    by_cases eq : i = j
    · subst j; fin_cases i <;> simp [diagSpec]
    · simp [diagSpec, eq]
  rw [kernel,e,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,reverse_ortho ho,
      Matrix.mul_smul,Matrix.smul_mul,projector]

theorem quadratic (ho : Orthogonal Q) (t : ℝ) :
    kernel t Q * kernel t Q = (t+1) • kernel t Q - t • (1 : Mat) := by
  rw [affine ho, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, (plane_of_ortho ho).2.1, smul_add]
  module

theorem kernel_trace (ho : Orthogonal Q) (t : ℝ) : trace (kernel t Q) = 2*(t+1) := by
  rw [affine ho, trace_add, trace_smul, (plane_of_ortho ho).2.2, trace_one]
  norm_num [Idx]
  ring

theorem trace_inverse (A : Matrix (Fin 2) (Fin 2) ℝ) : trace A⁻¹ = trace A / A.det := by
  rw [inv_def,Ring.inverse_eq_inv,trace_smul,adjugate_fin_two,trace_fin_two,trace_fin_two]
  simp [div_eq_inv_mul,add_comm]

/-- Trace reduction using the quadratic satisfied by the full matrix. -/
theorem trace_formula (ht : 1 < t) (ho : Orthogonal Q) (hne : i ≠ j) :
    err (kernel t Q) i j =
      t * trace (block (kernel t Q) i j) / (block (kernel t Q) i j).det := by
  let A := block (kernel t Q) i j
  have ha : IsUnit A.det := isUnit_iff_ne_zero.mpr (block_pos (positive ht ho) hne).det_pos.ne'
  have e : (kernel t Q).submatrix (pick i j) id * (kernel t Q).submatrix id (pick i j) =
      (t+1) • A - t • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,quadratic ho]
    simp only [submatrix_sub,submatrix_smul,Pi.sub_apply,Pi.smul_apply,
      submatrix_one _ (inj_pick hne)]
    rfl
  rw [err,trace_sub,approx,trace_mul_cycle,e,kernel_trace ho]
  change _ - trace (((t+1) • A - t • 1) * A⁻¹) = t * trace A / A.det
  rw [Matrix.sub_mul,Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_nonsing_inv A ha, trace_sub, trace_smul, trace_smul, trace_inverse, trace_one]
  norm_num
  ring

end Nystrom
