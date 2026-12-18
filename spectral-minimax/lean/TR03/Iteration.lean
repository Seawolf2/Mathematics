module
public import TR03.Lift
@[expose] public section
noncomputable section
namespace TR03
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {m n : ℕ} {z : ℝ} {μ : ℕ → ℝ}

theorem transport {v : κ → ℝ} (e : ι ≃ κ) (h : hard m (v ∘ e) z) : hard m v z := by
  obtain ⟨U,ho,hu⟩ := h
  let W := U.submatrix e.symm e.symm
  have E : gram v W = (gram (v ∘ e) U).submatrix e.symm e.symm := by
    have eq : diagonal v = (diagonal (v ∘ e)).submatrix e.symm e.symm := by
      rw [submatrix_diagonal _ _ e.symm.injective]
      simp
    unfold gram W
    rw [eq,transpose_submatrix,← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective,
      ← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective]
  refine ⟨W,?_,?_⟩
  · unfold W
    rw [transpose_submatrix,← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective, ho,
      submatrix_one _ e.symm.injective]
  intro f hf
  rw [E,submatrix_submatrix]
  exact hu _ (e.symm.injective.comp hf)

def pre (μ : ℕ → ℝ) (n : ℕ) := fun i : Fin n => μ i

theorem cat (μ : ℕ → ℝ) (k l : ℕ) :
    pre μ (k+l) ∘ finSumFinEquiv =
      Sum.elim (pre μ k) (fun i : Fin l => μ (k+i.val)) := by
  funext i
  cases i <;> simp [pre]

theorem grow (hp : ∀ i, 0 < μ i) (hm : Antitone μ)
    (hz : 0 ≤ z) (h : hard m (pre μ (n/2)) z) :
    hard m (pre μ n) (z/2 + μ (n/2)) := by
  let N := n/2
  have pair : hard m (pre μ (N+N)) (z/2+μ N) := by
    apply transport finSumFinEquiv
    rw [cat]
    exact double (fun i => hp _) (fun i => hp _) hz (hp N).le
      (fun i => hm (Nat.le_add_right _ _)) h
  have ext (l : ℕ) : hard m (pre μ (N+N+l)) (z/2+μ N) := by
    apply transport finSumFinEquiv
    rw [cat]
    apply pad (fun i => hp _) (fun i => hp _) _ pair
    intro i
    exact (hm (show N ≤ N+N+i.val by omega)).trans (by linarith)
  have eq : N+N+(n-(N+N)) = n := by unfold N; omega
  exact Eq.mp (congrArg (fun p => hard m (pre μ p) (z/2+μ N)) eq) (ext (n-(N+N)))

def hasBound (μ : ℕ → ℝ) (m n : ℕ) (C : ℝ) :=
  ∃ z, 0 ≤ z ∧ hard m (pre μ n) z ∧ ((n:ℝ)+1)*z ≤ C

/-- Transfer from a balanced prefix. The tail cost is additive, with no logarithm. -/
theorem dyadic {C : ℝ} (hp : ∀ i, 0 < μ i) (hm : Antitone μ)
    (hm0 : 0 < m) (hn : 4*m ≤ n)
    (base : ∀ N, 4*m ≤ N → N < 8*m → N ≤ n → hasBound μ m N C) :
    hasBound μ m n (C+6*∑ i ∈ Ico (2*m) (n/2), μ i) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n < 8*m
    · obtain ⟨z,hz,hw,he⟩ := base n hn small le_rfl
      exact ⟨z,hz,hw,he.trans (le_add_of_nonneg_right (by
        exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => (hp i).le)))⟩
    let N := n/2
    have nl : N < n := by unfold N; omega
    have ml : 4*m ≤ N := by unfold N; omega
    obtain ⟨z,hz,hw,he⟩ := ih N nl ml (fun p a b c => base p a b (c.trans nl.le))
    refine ⟨z/2+μ N,add_nonneg (by positivity) (hp N).le,grow hp hm hz hw,?_⟩
    have e : ∑ i ∈ Ico (2*m) (n/2), μ i =
        ∑ i ∈ Ico (2*m) (N/2), μ i + ∑ i ∈ Ico (N/2) N, μ i :=
      (sum_Ico_consecutive μ (by omega : 2*m ≤ N/2) (by omega : N/2 ≤ N)).symm
    have lo : ∑ _i ∈ Ico (N/2) N, μ N ≤ ∑ i ∈ Ico (N/2) N, μ i :=
      sum_le_sum fun _ hi => hm (mem_Ico.mp hi).2.le
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico] at lo
    have e1 : (n:ℝ)+1 ≤ 2*((N:ℝ)+1) := by exact_mod_cast (show n+1 ≤ 2*(N+1) by unfold N; omega)
    have e2 : (n:ℝ)+1 ≤ 6*((N-N/2:ℕ):ℝ) := by
      exact_mod_cast (show n+1 ≤ 6*(N-N/2) by unfold N; omega)
    rw [e]
    linarith only [he,lo,mul_le_mul_of_nonneg_right e1 hz,
      mul_le_mul_of_nonneg_right e2 (hp N).le]

end TR03
