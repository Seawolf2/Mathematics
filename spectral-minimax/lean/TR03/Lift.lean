module
public import TR03.Energy
@[expose] public section
noncomputable section
namespace TR03
open Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {μ ν : ι → ℝ} {Q : Sq ι} {z r : ℝ} {m : ℕ}

def gram (μ : ι → ℝ) (Q : Sq ι) := Qᵀ * diagonal μ * Q
def hard (m : ℕ) (μ : ι → ℝ) (z : ℝ) :=
  ∃ Q : Sq ι, Q * Qᵀ = 1 ∧ ∀ f : Fin m → ι, Function.Injective f →
    low ((gram μ Q).submatrix f f) z

theorem gpd (hp : ∀ i, 0 < μ i) (ho : Q*Qᵀ = 1) : (gram μ Q).PosDef := by
  have hu : IsUnit Q := ⟨⟨Q,Qᵀ,ho,mul_eq_one_comm.mp ho⟩,rfl⟩
  simpa [gram] using (PosDef.diagonal hp).conjTranspose_mul_mul_same
    (mulVec_injective_of_isUnit hu)

theorem perturb (ho : Q*Qᵀ = 1) (h : ∀ i, μ i ≤ ν i + r)
    {f : κ → ι} (hf : Function.Injective f) (x : κ → ℝ) :
    energy ((gram μ Q).submatrix f f) x ≤
      energy ((gram ν Q).submatrix f f) x + r*(x ⬝ᵥ x) := by
  have idn : Qᵀ * Q = 1 := mul_eq_one_comm.mp ho
  have d : diagonal (fun i => ν i + r - μ i) = diagonal ν + r • (1 : Sq ι) - diagonal μ := by
    ext i j
    by_cases ij : i = j
    · subst j; simp
    · simp [ij]
  have p := ((posSemidef_diagonal_iff (d := fun i => ν i + r - μ i)).mpr
    (fun i => sub_nonneg.mpr (h i))).conjTranspose_mul_mul_same Q
  rw [d,conjTranspose_eq_transpose_of_trivial,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,
    Matrix.mul_one,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,idn] at p
  have t := (p.submatrix f).dotProduct_mulVec_nonneg x
  simp only [star_trivial,submatrix_sub,Pi.sub_apply,submatrix_add,Pi.add_apply,submatrix_smul,
    Pi.smul_apply,submatrix_one _ hf,sub_mulVec,add_mulVec,smul_mulVec,one_mulVec,
    dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul] at t
  unfold energy gram
  linarith only [t]

omit [Fintype ι] [DecidableEq ι] in
theorem collapsed {A : Sq ι} {B : Sq κ} {f : κ → ι}
    (hf : ¬ Function.Injective f) (hb : B.PosDef)
    (h : ∀ x, energy B x ≤ energy (A.submatrix f f) x / 2 + r * (x ⬝ᵥ x)) :
    low B r := by
  unfold Function.Injective at hf
  push Not at hf
  obtain ⟨i,j,e,ne⟩ := hf
  let x : κ → ℝ := Pi.single i 1 - Pi.single j 1
  have p : 0 < x ⬝ᵥ x := by
    simp [x,ne,ne.symm]
  have z : (A.submatrix f f) *ᵥ x = 0 := by
    funext k
    simp [x,mulVec_sub,e]
  apply test_vector hb p
  simpa [energy,z] using h x

theorem monotone_low {A : Sq ι} (ha : A.PosDef) (h : low A z) (zr : z ≤ r) : low A r :=
  le_trans h (mul_le_mul_of_nonneg_right zr ha.inv.posSemidef.trace_nonneg)

def twin (Q : Sq ι) : Sq (ι ⊕ ι) :=
  √(1/2:ℝ) • fromBlocks Q Q (1 : Sq ι) (-1)

theorem twin_ortho (ho : Q*Qᵀ = 1) : twin Q * (twin Q)ᵀ = 1 := by
  rw [twin,transpose_smul,fromBlocks_transpose,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Real.mul_self_sqrt (by norm_num),fromBlocks_multiply,fromBlocks_smul]
  simp only [transpose_neg,transpose_one,ho,Matrix.mul_one,Matrix.one_mul,Matrix.mul_neg,
    Matrix.neg_mul,neg_neg,add_neg_cancel,smul_zero]
  have h : (1/2:ℝ) • ((1 : Sq ι)+1) = 1 := by module
  rw [h,fromBlocks_one]

def foldIdx : ι ⊕ ι → ι := Sum.elim id id

theorem twin_gram (Q : Sq ι) (μ : ι → ℝ) :
    gram (Sum.elim μ (fun _ => 0)) (twin Q) =
      (1/2:ℝ) • (gram μ Q).submatrix foldIdx foldIdx := by
  have diag : diagonal (Sum.elim μ (fun _ : ι => 0)) =
      fromBlocks (diagonal μ) 0 0 (0 : Sq ι) := by
    ext i j
    cases i <;> cases j <;> simp [diagonal_apply]
  rw [gram,twin,transpose_smul,fromBlocks_transpose,diag,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,Real.mul_self_sqrt (by norm_num),fromBlocks_multiply,
    fromBlocks_multiply]
  ext i j
  cases i <;> cases j <;> simp [foldIdx,gram]

theorem double (hp : ∀ i, 0 < μ i) (hq : ∀ i, 0 < ν i)
    (hz : 0 ≤ z) (hr : 0 ≤ r) (hv : ∀ i, ν i ≤ r) (h : hard m μ z) :
    hard m (Sum.elim μ ν) (z/2+r) := by
  obtain ⟨U,ho,hw⟩ := h
  refine ⟨twin U,twin_ortho ho,?_⟩
  intro f hf
  have pos : ∀ i, 0 < Sum.elim μ ν i := by rintro (i|i); exact hp i; exact hq i
  have pd := (gpd pos (twin_ortho ho)).submatrix hf
  have small : ∀ i, Sum.elim μ ν i ≤ Sum.elim μ (fun _ => 0) i + r := by
    rintro (i|i)
    · simpa
    · simpa using hv i
  have he (x : Fin m → ℝ) :
      energy ((gram (Sum.elim μ ν) (twin U)).submatrix f f) x ≤
      energy ((gram μ U).submatrix (foldIdx ∘ f) (foldIdx ∘ f)) x / 2 + r*(x ⬝ᵥ x) := by
    have p := perturb (twin_ortho ho) small hf x
    rw [twin_gram,submatrix_smul,Pi.smul_apply,Pi.smul_apply,submatrix_submatrix] at p
    unfold energy at *
    rw [smul_mulVec,dotProduct_smul,smul_eq_mul] at p
    linarith only [p]
  by_cases inj : Function.Injective (foldIdx ∘ f)
  · exact transfer ((gpd hp ho).submatrix inj) pd hr (hw _ inj) he
  · exact monotone_low pd (collapsed inj pd he) (by linarith)

theorem pad {η : κ → ℝ} (hp : ∀ i, 0 < μ i) (hq : ∀ i, 0 < η i)
    (hv : ∀ i, η i ≤ z) (h : hard m μ z) :
    hard m (Sum.elim μ η) z := by
  obtain ⟨U,ho,hw⟩ := h
  let W := fromBlocks U 0 0 (1 : Sq κ)
  have ort : W*Wᵀ = 1 := by
    unfold W
    rw [fromBlocks_transpose,fromBlocks_multiply]
    simp [ho,fromBlocks_one]
  have diag : diagonal (Sum.elim μ η) = fromBlocks (diagonal μ) 0 0 (diagonal η) := by
    ext i j
    cases i <;> cases j <;> simp [diagonal_apply]
  have e : gram (Sum.elim μ η) W = fromBlocks (gram μ U) 0 0 (diagonal η) := by
    unfold gram W
    rw [fromBlocks_transpose,diag,fromBlocks_multiply,fromBlocks_multiply]
    simp
  refine ⟨W,ort,?_⟩
  intro f hf
  by_cases he : ∃ i j, f i = Sum.inr j
  · obtain ⟨i,j,eq⟩ := he
    have pd := (gpd (μ := Sum.elim μ η) (by rintro (u|u); exact hp u; exact hq u) ort).submatrix hf
    apply test_vector pd (x := Pi.single i 1) (by simp)
    simpa [energy,e,eq] using hv j
  · have ex (i) : ∃ j, f i = Sum.inl j := by
      cases h : f i with
      | inl j => exact ⟨j,rfl⟩
      | inr j => exact (he ⟨i,j,h⟩).elim
    choose g hg using ex
    have inj : Function.Injective g := by
      intro i j h
      apply hf
      rw [hg,hg,h]
    have E : (gram (Sum.elim μ η) W).submatrix f f = (gram μ U).submatrix g g := by
      ext i j
      simp [hg,e]
    rw [E]
    exact hw _ inj

end TR03
