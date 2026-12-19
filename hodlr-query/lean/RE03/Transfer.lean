module
public import RE03.Baseline
public import RE03.Tree

/-! Transfers explicitly separating the analytical inputs from the formal conclusions. -/
@[expose] public section
noncomputable section
namespace RE03
open MeasureTheory

/-- Aggregate the selection scores with an ideal leading cost B, trace slack δ and
unit empirical slack. The conclusion includes the case of heterogeneous ranks. -/
theorem selected_average (v score risk : ℕ → ℝ) (B δ : ℝ) (t : ℕ)
    (hbudget : v 0 ≤ t*B) (ht : 0 ≤ v t)
    (step : ∀ i < t, score i ≤ 2*(v i - v (i+1)) + 2*B + 3*δ)
    (cert : ∀ i < t, risk i ≤ 2*(score i+1)) :
    ∑ i ∈ Finset.range t, risk i ≤ t*(8*B+6*δ+2) := by
  have r : ∑ i ∈ Finset.range t, risk i ≤
      ∑ i ∈ Finset.range t, 2*(score i+1) :=
    Finset.sum_le_sum fun i hi => cert i (Finset.mem_range.mp hi)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at r
  linarith [selection_bound v score B δ t step]

/-- Combining the two square-root terms. The hypotheses correspond to the three
lower constraints on p obtained from the retained-rank cutoff. -/
theorem risk_coefficients {k L p r η : ℝ}
    (hk : 0 < k) (_hl : 1 ≤ L) (hp : 0 < p) (hr : 0 < r) (he : 0 < η)
    (cap : r ≤ k*L) (p₁ : k*L ≤ η*p) (p₂ : k ≤ η^2*p)
    (threshold : r = k*L ∨ k ≤ η*r) :
    (k*L+r)/p ≤ 2*η ∧ Real.sqrt (k/p) + k*Real.sqrt (L/(r*p)) ≤ 2*η := by
  have h₁ : Real.sqrt (k/p) ≤ η :=
    (Real.sqrt_le_iff).mpr ⟨he.le, (div_le_iff₀ hp).mpr p₂⟩
  have h₂ : k^2 * L ≤ η^2 * (r*p) := by
    rcases threshold with ht|ht
    · rw [ht]
      nlinarith [mul_le_mul_of_nonneg_right p₂ (show 0 ≤ k*L by nlinarith)]
    · have h := mul_le_mul p₁ ht hk.le (mul_nonneg he.le hp.le)
      nlinarith
  have h₃ : k*Real.sqrt (L/(r*p)) ≤ η := by
    rw [←le_div_iff₀' hk, Real.sqrt_le_iff, div_pow]
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact ⟨(div_le_iff₀ hp).mpr (by linarith),by linarith⟩

/-- Conditional query theorem in the measurable two-sided model. No distributional
or integrability premise here is supplied implicitly. An algorithm and the stated
analytical risk bounds must be provided as inputs. -/
theorem from_expected_risk {k h q : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ε : ℝ} (he : 0 < ε)
    (s : Strategy (size k h) q Ω)
    (proper : ∀ A ω, Proper k h (s.run A ω))
    (intg : ∀ A, Integrable (fun ω => loss A (s.run A ω) - optSq k h A) μ)
    (risk : ∀ A, (∫ ω, loss A (s.run A ω) - optSq k h A ∂μ) ≤ ε*optSq k h A/50) :
    Achieves k h ε μ s ∧ qStar k h ε ≤ min (2^h*k) q ∧
      (∀ A, Proper k h A → ∀ᵐ ω ∂μ, A = s.run A ω) := by
  have ok (A : Mat (size k h)) := expected_excess he A (s.measurable_run A)
    (proper A) (intg A) (risk A)
  have a : Achieves k h ε μ s := fun A => ⟨proper A,(ok A).1⟩
  refine ⟨a, le_min ?_ ?_, fun A => (ok A).2⟩
  · rw [←size_eq]
    exact Nat.sInf_le (s := {i | Feasible k h ε i}) (feasible_full k h he)
  · exact Nat.sInf_le (s := {i | Feasible k h ε i})
      (show Feasible k h ε q from ⟨Ω,inferInstance,μ,inferInstance,s,a⟩)

end RE03
