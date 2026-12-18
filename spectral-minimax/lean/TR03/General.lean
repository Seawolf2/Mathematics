module
public import TR03.Complement
public import Mathlib.Topology.Instances.Matrix
@[expose] public section
noncomputable section
namespace TR03
open Matrix Finset

abbrev Indexing (k m : ℕ) := (Fin k ⊕ Fin m) ≃ Fin (k+m)
variable {k m n : ℕ}
def sel (e : Indexing k m) : Fin k → Fin (k+m) := e ∘ Sum.inl
def rest (e : Indexing k m) : Fin m → Fin (k+m) := e ∘ Sum.inr
theorem injS (e : Indexing k m) : Function.Injective (sel e) := e.injective.comp Sum.inl_injective
theorem injT (e : Indexing k m) : Function.Injective (rest e) := e.injective.comp Sum.inr_injective

def nys (A : Sq (Fin (k+m))) (e : Indexing k m) :=
  A.submatrix id (sel e) * (A.submatrix (sel e) (sel e))⁻¹ * A.submatrix (sel e) id
def loss (A : Sq (Fin (k+m))) (e : Indexing k m) := trace (A - nys A e)
theorem exists_index (k m : ℕ) : (univ : Finset (Indexing k m)).Nonempty :=
  ⟨finSumFinEquiv,mem_univ _⟩
def optimum (k m : ℕ) (A : Sq (Fin (k+m))) :=
  univ.inf' (exists_index k m) (loss A)
def X (k m : ℕ) (v : Fin (k+m) → ℝ) :=
  sSup {x | ∃ Q : Sq (Fin (k+m)), Q*Qᵀ = 1 ∧ x = optimum k m (gram v Q)}
def Y (k m : ℕ) (spec : ℕ → ℝ) :=
  ((k:ℝ)+1)*es spec (range (k+m)) (k+1)/es spec (range (k+m)) k
def R (k m : ℕ) := sSup {x | ∃ spec : ℕ → ℝ, (∀ i, 0 < spec i) ∧
  x = Y k m spec / X k m (pre spec (k+m))}

theorem split_sum (e : Indexing k m) (f : Fin (k+m) → ℝ) :
    ∑ i, f i = ∑ i, f (sel e i) + ∑ i, f (rest e i) := by
  rw [← Equiv.sum_comp e f,Fintype.sum_sum_type]
  rfl

theorem general_schur {A : Sq (Fin (k+m))} (hk : A.PosDef) (e : Indexing k m) :
    loss A e = trace ((A⁻¹).submatrix (rest e) (rest e))⁻¹ := by
  let S := sel e
  let T := rest e
  let B := A - nys A e
  have u := (isUnit_iff_isUnit_det _).mp (hk.submatrix (injS e)).isUnit
  have v := (isUnit_iff_isUnit_det _).mp hk.isUnit
  have zero : B.submatrix id S = 0 := by
    unfold B S nys
    rw [submatrix_sub,Pi.sub_apply,Pi.sub_apply,
        Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id,
        submatrix_submatrix,Function.comp_id,Function.id_comp,Matrix.mul_assoc,
        nonsing_inv_mul _ u,Matrix.mul_one,sub_self]
  have z (i j) : B i (S j) = 0 := congrArg (fun M => M i j) zero
  have pr : (B*A⁻¹).submatrix T T = 1 := by
    have h : A.submatrix S id * A⁻¹.submatrix id T = 0 := by
      rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,mul_nonsing_inv A v]
      ext i j
      simp [S,T,sel,rest]
    have g := Matrix.submatrix_mul (A.submatrix S id) A⁻¹ id id T Function.bijective_id
    rw [submatrix_id_id,h] at g
    unfold B nys
    rw [Matrix.sub_mul,mul_nonsing_inv A v,submatrix_sub,Pi.sub_apply,Pi.sub_apply,
        submatrix_one T (injT e), Matrix.mul_assoc,
        Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,g, Matrix.mul_zero,sub_zero]
  have eq : (A⁻¹.submatrix T T)⁻¹ = B.submatrix T T := by
    apply inv_eq_left_inv
    rw [← pr]
    ext x y
    rw [submatrix_apply,Matrix.mul_apply,Matrix.mul_apply,split_sum e]
    simp [show sel e = S from rfl,show rest e = T from rfl,z]
  change trace B = trace (A⁻¹.submatrix T T)⁻¹
  rw [eq,trace,split_sum e]
  simp [show sel e = S from rfl,show rest e = T from rfl,z,trace]

theorem compact_orth (n : ℕ) : IsCompact {Q : Sq (Fin n) | Q*Qᵀ = 1} := by
  have box : IsCompact ((Set.Icc (-1 : ℝ) 1).matrix : Set (Sq (Fin n))) := isCompact_Icc.matrix
  apply box.of_isClosed_subset
  · exact isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const
  intro Q hQ i j
  have row : ∑ u, (Q i u)^2 = 1 := by
    simpa [Matrix.mul_apply,sq] using
      congrArg (fun M : Sq (Fin n) => M i i) (show Q * Qᵀ = 1 from hQ)
  have e : (Q i j)^2 ≤ 1 := by
    rw [← row]
    exact Finset.single_le_sum (f := fun u => (Q i u)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  constructor <;> nlinarith

theorem precision {v : Fin n → ℝ} (hv : ∀ i, 0 < v i)
    {Q : Sq (Fin n)} (ho : Q*Qᵀ = 1) :
    (gram v Q)⁻¹ = gram (fun i => (v i)⁻¹) Q := by
  have dd : diagonal v * diagonal (fun i => (v i)⁻¹) = (1 : Sq (Fin n)) := by
    rw [diagonal_mul_diagonal]
    simp [fun i => (hv i).ne']
  apply inv_eq_right_inv
  unfold gram
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,Matrix.mul_assoc _ Q,ho,Matrix.mul_one,
    Matrix.mul_assoc _ (diagonal v),dd,Matrix.mul_one,mul_eq_one_comm.mp ho]

theorem maximumX {v : Fin (k+m) → ℝ} (hv : ∀ i, 0 < v i) :
    IsGreatest {x | ∃ Q : Sq (Fin (k+m)), Q*Qᵀ = 1 ∧ x = optimum k m (gram v Q)} (X k m v) := by
  have ck : Continuous (fun Q => gram (fun i => (v i)⁻¹) Q) :=
    (continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id
  have ce (e : Indexing k m) :
      ContinuousOn (fun Q => loss (gram v Q) e) {Q | Q*Qᵀ = 1} := by
    let A := fun Q => (gram (fun i => (v i)⁻¹) Q).submatrix (rest e) (rest e)
    have cb : Continuous A := ck.matrix_submatrix (rest e) (rest e)
    apply (cb.matrix_adjugate.matrix_trace.continuousOn.div cb.matrix_det.continuousOn
      (fun _ ho => ((gpd (μ := fun i => (v i)⁻¹)
        (fun i => inv_pos.mpr (hv i)) ho).submatrix (injT e)).det_pos.ne')).congr
    intro Q ho
    dsimp only [Pi.div_apply,A]
    rw [general_schur (gpd hv ho),precision hv ho,Matrix.inv_def,Ring.inverse_eq_inv,
      trace_smul,smul_eq_mul,div_eq_inv_mul]
  have cb : ContinuousOn (fun Q => optimum k m (gram v Q)) {Q | Q*Qᵀ = 1} :=
    ContinuousOn.finset_inf'_apply (f := fun e Q => loss (gram v Q) e)
      (exists_index k m) (fun e _ => ce e)
  obtain ⟨U,hu,hm⟩ := (compact_orth (k+m)).exists_isMaxOn ⟨1,by simp⟩ cb
  have g : IsGreatest {x | ∃ Q : Sq (Fin (k+m)), Q*Qᵀ = 1 ∧ x = optimum k m (gram v Q)}
      (optimum k m (gram v U)) := by
    refine ⟨⟨_,hu,rfl⟩,?_⟩
    rintro _ ⟨Q,hq,rfl⟩
    exact hm hq
  unfold X
  rw [g.csSup_eq]
  exact g

end TR03
