module
public import Nystrom
public import Mathlib.Data.Fin.Tuple.Sort
public import TR03.Threshold
@[expose] public section
noncomputable section
namespace TR03
open Matrix Nystrom

abbrev Vec := Idx → ℝ
def pos (v : Vec) := ∀ i, 0 < v i
def orbit (v : Vec) (Q : Mat) := Qᵀ * diagonal v * Q
def bench (v : Vec) := 3*e₃ v / e₂ v
def value (v : Vec) := sSup {x | ∃ Q, Orthogonal Q ∧ x = best (orbit v Q)}
def ratios := {z : ℝ | ∃ v : Vec, pos v ∧ z = bench v / value v}
def R42 := sSup ratios

variable {v : Vec} {Q : Mat}

theorem definite (hv : pos v) (ho : Orthogonal Q) : (orbit v Q).PosDef := by
  have hu : IsUnit Q := ⟨⟨Q,Qᵀ,ho,reverse_ortho ho⟩,rfl⟩
  simpa [orbit] using (PosDef.diagonal hv).conjTranspose_mul_mul_same
    (mulVec_injective_of_isUnit hu)

theorem inverse (hv : pos v) (ho : Orthogonal Q) :
    (orbit v Q)⁻¹ = orbit (fun i => (v i)⁻¹) Q := by
  have dd : diagonal v * diagonal (fun i => (v i)⁻¹) = (1 : Mat) := by
    rw [diagonal_mul_diagonal]
    simp [fun i => (hv i).ne']
  apply inv_eq_right_inv
  unfold orbit
  change Q * Qᵀ = 1 at ho
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,Matrix.mul_assoc _ Q,ho,Matrix.mul_one,
    Matrix.mul_assoc _ (diagonal v),dd,Matrix.mul_one,reverse_ortho ho]

theorem invError (hv : pos v) (ho : Orthogonal Q) {i j k l : Idx} (s : Split i j k l) :
    err (orbit v Q) i j =
      trace (block ((orbit v Q)⁻¹) k l) / (block ((orbit v Q)⁻¹) k l).det := by
  rw [(schur (definite hv ho) s).2,trace_inverse]

theorem attain (hv : pos v) :
    IsGreatest {x | ∃ Q, Orthogonal Q ∧ x = best (orbit v Q)} (value v) := by
  have ck : Continuous (fun Q => orbit (fun i => (v i)⁻¹) Q) :=
    (continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id
  have ce {i j k l : Idx} (s : Split i j k l) :
      ContinuousOn (fun Q => err (orbit v Q) i j) {Q | Orthogonal Q} := by
    have cb : Continuous (fun Q => block (orbit (fun i => (v i)⁻¹) Q) k l) :=
      ck.matrix_submatrix (pick k l) (pick k l)
    apply (cb.matrix_trace.continuousOn.div cb.matrix_det.continuousOn
      (fun _ ho => (block_pos (definite (v := fun i => (v i)⁻¹)
        (fun i => inv_pos.mpr (hv i)) ho) s.right).det_pos.ne')).congr
    intro Q ho
    dsimp only
    rw [invError hv ho s,inverse hv ho]
    rfl
  have cb : ContinuousOn (fun Q => best (orbit v Q)) {Q | Orthogonal Q} :=
    ((ce s01).inf (ce s01.swap)).inf (((ce s02).inf (ce s02.swap)).inf
       ((ce s03).inf (ce s03.swap)))
  obtain ⟨U,hu,hm⟩ := Nystrom.compact.exists_isMaxOn
    ⟨1,by change (1 : Mat) * (1 : Mat)ᵀ = 1; simp⟩ cb
  have g : IsGreatest {x | ∃ Q, Orthogonal Q ∧ x = best (orbit v Q)}
      (best (orbit v U)) := by
    refine ⟨⟨_,hu,rfl⟩,?_⟩
    rintro _ ⟨Q,hq,rfl⟩
    exact hm hq
  unfold value
  rw [g.csSup_eq]
  exact g

theorem rearrange (v : Vec) (e : Equiv.Perm Idx) (Q : Mat) (ho : Orthogonal Q) :
    ∃ U, Orthogonal U ∧ orbit v U = orbit (v ∘ e) Q := by
  let U := Q.submatrix e.symm id
  refine ⟨U,?_,?_⟩
  · unfold Orthogonal U
    rw [transpose_submatrix,← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      (show Q*Qᵀ = 1 from ho),submatrix_one _ e.symm.injective]
  · have eq : Q = U.submatrix e id := by ext; simp [U]
    conv_rhs => rw [eq]
    rw [orbit,orbit,← submatrix_diagonal v e e.injective,transpose_submatrix U e id,
        ← Matrix.submatrix_mul _ _ _ e _ e.bijective,
        ← Matrix.submatrix_mul _ _ _ e _ e.bijective, submatrix_id_id]

theorem elem2 (v : Vec) :
    2*e₂ v = (∑ i, v i)^2 - ∑ i, v i ^ 2 := by
  norm_num [e₂,six,Fin.sum_univ_succ]
  ring

theorem reciprocal (hv : pos v) :
    bench v = 3*(∑ i, (v i)⁻¹) / e₂ (fun i => (v i)⁻¹) := by
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  have h3 := hv 3
  norm_num [bench,e₃,e₂,six,Fin.sum_univ_succ]
  field_simp
  ring

theorem rebench (hv : pos v) (e : Equiv.Perm Idx) : bench (v ∘ e) = bench v := by
  let z : Vec := fun i => (v i)⁻¹
  have h : e₂ (z ∘ e) = e₂ z := by
    have eq := elem2 (z ∘ e)
    simp only [Function.comp_apply, Equiv.sum_comp e z, Equiv.sum_comp e (fun i => z i^2)] at eq
    linarith only [eq,elem2 z]
  rw [reciprocal (v := v ∘ e) (fun i => hv _),reciprocal hv]
  change 3*(∑ i, z (e i))/e₂ (z ∘ e) = 3*(∑ i, z i)/e₂ z
  rw [Equiv.sum_comp e z,h]

end TR03
