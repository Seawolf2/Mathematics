module
public import TR03.Iteration
@[expose] public section
noncomputable section
namespace TR03
open Matrix Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {μ ν : ι → ℝ} {η : κ → ℝ} {Q : Sq ι} {V : Sq κ} {z : ℝ}

def spread (v : ι → ℝ) (z : ℝ) :=
  ∃ Q : Sq ι, Q*Qᵀ = 1 ∧ ∀ i, gram v Q i i ≤ z

theorem spread_relabel (e : ι ≃ κ) (h : spread (η ∘ e) z) : spread η z := by
  obtain ⟨U,ho,hu⟩ := h
  let W := U.submatrix e.symm e.symm
  have E : gram η W = (gram (η ∘ e) U).submatrix e.symm e.symm := by
    have eq : diagonal η = (diagonal (η ∘ e)).submatrix e.symm e.symm := by
      rw [submatrix_diagonal _ _ e.symm.injective]
      simp
    unfold gram W
    rw [eq,transpose_submatrix,← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective,
      ← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective]
  refine ⟨W,?_,?_⟩
  · unfold W
    rw [transpose_submatrix,← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective,ho,
      submatrix_one _ e.symm.injective]
  rw [E]
  exact fun i => hu _

omit [Fintype ι] [Fintype κ] in
theorem diag_sum (μ : ι → ℝ) (η : κ → ℝ) :
    diagonal (Sum.elim μ η) = fromBlocks (diagonal μ) 0 0 (diagonal η) := by
  ext i j
  cases i <;> cases j <;> simp [diagonal_apply]

def direct (Q : Sq ι) (V : Sq κ) := fromBlocks Q 0 0 V

theorem direct_ortho (ho : Q*Qᵀ = 1) (hv : V*Vᵀ = 1) :
    direct Q V * (direct Q V)ᵀ = 1 := by
  unfold direct
  rw [fromBlocks_transpose,fromBlocks_multiply]
  simp [ho,hv,fromBlocks_one]

theorem direct_gram (μ : ι → ℝ) (η : κ → ℝ) (Q : Sq ι) (V : Sq κ) :
    gram (Sum.elim μ η) (direct Q V) = direct (gram μ Q) (gram η V) := by
  unfold gram direct
  rw [fromBlocks_transpose,diag_sum,fromBlocks_multiply,fromBlocks_multiply]
  simp

theorem spread_pair {x y : ℝ} (a : spread μ x) (b : spread ν y) :
    spread (Sum.elim μ ν) ((x+y)/2) := by
  obtain ⟨U,ho,h⟩ := a
  obtain ⟨W,hw,g⟩ := b
  let T := twin (1 : Sq ι)
  have tor : T*Tᵀ = 1 := twin_ortho (by simp)
  refine ⟨direct U W * T,?_,?_⟩
  · rw [transpose_mul,← Matrix.mul_assoc, Matrix.mul_assoc _ T,tor,Matrix.mul_one,direct_ortho ho hw]
  have e : gram (Sum.elim μ ν) (direct U W * T) =
      Tᵀ * direct (gram μ U) (gram ν W) * T := by
    rw [← direct_gram]
    simp only [gram,transpose_mul,Matrix.mul_assoc]
  rw [e]
  unfold T twin direct
  rw [transpose_smul,fromBlocks_transpose,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul, Real.mul_self_sqrt (by norm_num),fromBlocks_multiply,fromBlocks_multiply]
  rintro (i|i) <;> simp <;> linarith only [h i,g i]

theorem spread_pad (a : spread μ z) (h : ∀ i, η i ≤ z) :
    spread (Sum.elim μ η) z := by
  obtain ⟨U,ho,hw⟩ := a
  refine ⟨direct U 1,direct_ortho ho (by simp),?_⟩
  rw [direct_gram]
  rintro (i|i)
  · exact hw i
  · simpa [gram,direct] using h i

theorem distribute (n : ℕ) (v : ℕ → ℝ) (hp : ∀ i, 0 < v i) (hm : Antitone v) :
    spread (pre v n) (2*(∑ i ∈ range n, v i)/((n:ℝ)+1)) := by
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases h : n ≤ 1
    · interval_cases n
      · exact ⟨1,by simp,fun i => Fin.elim0 i⟩
      · refine ⟨1,by simp,?_⟩
        intro i; fin_cases i; norm_num [pre,gram]
    let N := n/2
    have l : N < n := by unfold N; omega
    have l2 : N+N ≤ n := by unfold N; omega
    have p := ih N l v hp hm
    have q := ih N l (fun i => v (N+i)) (fun i => hp _) (fun i j le => hm (by omega))
    let z := 2*(∑ i ∈ range n, v i)/((n:ℝ)+1)
    have pair : spread (pre v (N+N)) z := by
      apply spread_relabel finSumFinEquiv
      rw [cat]
      obtain ⟨U,ho,hu⟩ := spread_pair p q
      refine ⟨U,ho,fun i => (hu i).trans ?_⟩
      unfold z
      have e1 : (n:ℝ)+1 ≤ 2*((N:ℝ)+1) := by
        exact_mod_cast (show n+1 ≤ 2*(N+1) by unfold N; omega)
      have e2 := sum_le_sum_of_subset_of_nonneg (range_mono l2) (fun i _ _ => (hp i).le)
      rw [sum_range_add] at e2
      have e3 : 0 ≤ ∑ i ∈ range n, v i := sum_nonneg (fun i _ => (hp i).le)
      field_simp
      linarith only [mul_le_mul_of_nonneg_left e2 (show 0 ≤ (n:ℝ)+1 by positivity),
        mul_le_mul_of_nonneg_right e1 e3]
    have ext (k : ℕ) : spread (pre v (N+N+k)) z := by
      apply spread_relabel finSumFinEquiv
      rw [cat]
      apply spread_pad pair
      intro i
      have e : ∑ _ ∈ range n, v (N+N+i.val) ≤ ∑ j ∈ range n, v j := by
        apply sum_le_sum
        intro j hj
        apply hm
        have := mem_range.mp hj
        unfold N
        omega
      rw [sum_const,card_range,nsmul_eq_mul] at e
      apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
      have nh : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith only [e,mul_nonneg (sub_nonneg.mpr nh) (hp (N+N+i.val)).le]
    exact Eq.mp (congrArg (fun p => spread (pre v p) z)
      (show N+N+(n-(N+N)) = n by omega)) (ext (n-(N+N)))

end TR03
