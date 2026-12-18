module
public import Mathlib.Topology.Instances.Matrix
public import Nystrom.Minors

@[expose] public section
noncomputable section
namespace Nystrom
open Matrix Filter Topology

theorem compact : IsCompact {Q | Orthogonal Q} := by
  have box : IsCompact ((Set.Icc (-1 : ℝ) 1).matrix : Set Mat) := isCompact_Icc.matrix
  apply box.of_isClosed_subset
  · exact isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const
  intro Q hQ i j
  have row : ∑ u, (Q i u)^2 = 1 := by
    simpa [Matrix.mul_apply,sq] using
      congrArg (fun M : Mat => M i i) (show Q * Qᵀ = 1 from hQ)
  have e : (Q i j)^2 ≤ 1 := by
    rw [← row]
    exact Finset.single_le_sum (f := fun u => (Q i u)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  constructor <;> nlinarith

theorem continuous_best {t : ℝ} (ht : 1 < t) :
    ContinuousOn (fun Q => best (kernel t Q)) {Q | Orthogonal Q} := by
  have ck : Continuous (kernel t) :=
    (continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id
  have ce (i j : Idx) (hne : i ≠ j) :
      ContinuousOn (fun Q => err (kernel t Q) i j) {Q | Orthogonal Q} := by
    have cb : Continuous (fun Q => block (kernel t Q) i j) :=
      ck.matrix_submatrix (pick i j) (pick i j)
    apply ((continuous_const.mul cb.matrix_trace).continuousOn.div cb.matrix_det.continuousOn
      (fun _ ho => (block_pos (positive ht ho) hne).det_pos.ne') (f := fun Q => t * _)).congr
    intro Q ho
    exact trace_formula ht ho hne
  exact ((ce 0 1 s01.left).inf (ce 2 3 s01.right)).inf
    (((ce 0 2 s02.left).inf (ce 1 3 s02.right)).inf
      ((ce 0 3 s03.left).inf (ce 1 2 s03.right)))

theorem existence {t : ℝ} (ht : 1 < t) :
    ∃ Q, Orthogonal Q ∧ IsMaxOn (fun U => best (kernel t U)) {U | Orthogonal U} Q :=
  compact.exists_isMaxOn ⟨1,by change (1 : Mat) * (1 : Mat)ᵀ = 1; simp⟩ (continuous_best ht)

theorem limit_one : Tendsto ratio (𝓝[>] 1) (𝓝 1) := by
  have h : ContinuousAt ratio 1 := by unfold ratio; fun_prop (disch := norm_num)
  have he : ratio 1 = 1 := by
    have s : √(4 : ℝ) = 2 := by norm_num
    norm_num [ratio,s]
  simpa only [he] using (h.continuousWithinAt (s := Set.Ioi 1)).tendsto

def scaled (u : ℝ) :=
  (3*(1+u)+√((1+u)*(5-3*u)))*(1+4*u+u^2)/(6*(1+u)*(1+3*u))

theorem limit_infty : Tendsto ratio atTop (𝓝 ((3+√5)/6)) := by
  have h : ContinuousAt scaled 0 := by unfold scaled; fun_prop (disch := norm_num)
  have he : scaled 0 = (3+√5)/6 := by norm_num [scaled]
  rw [← he]
  apply (h.tendsto.comp tendsto_inv_atTop_zero).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have tp : 0 < t := by linarith
  have e : (1+t⁻¹)*(5-3*t⁻¹) = (t+1)*(5*t-3)/t^2 := by field_simp
  change scaled t⁻¹ = ratio t
  unfold scaled ratio
  rw [e,Real.sqrt_div (by nlinarith),Real.sqrt_sq tp.le]
  field_simp

end Nystrom
