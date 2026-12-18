module
public import Mathlib
@[expose] public section

noncomputable section
open Filter Topology MeasureTheory Finset
open scoped ComplexConjugate
namespace Tridisc

abbrev Idx := ℕ × ℕ × ℕ
abbrev Point := ℂ × ℂ × ℂ
abbrev Coeff := Idx → ℂ

def deg (i : Idx) := i.1 + i.2.1 + i.2.2
def mon (z : Point) (i : Idx) : ℂ := z.1^i.1 * z.2.1^i.2.1 * z.2.2^i.2.2
def disc (z : Point) := ‖z.1‖ < 1 ∧ ‖z.2.1‖ < 1 ∧ ‖z.2.2‖ < 1
def closed (z : Point) := ‖z.1‖ ≤ 1 ∧ ‖z.2.1‖ ≤ 1 ∧ ‖z.2.2‖ ≤ 1

def val (a : Coeff) (z : Point) := ∑' i, a i * mon z i
def absSum (a : Coeff) (r : ℝ) := ∑' i, ‖a i‖ * r ^ deg i
def Series (a : Coeff) := ∀ z, disc z → Summable fun i => a i * mon z i
def Schur (a : Coeff) := Series a ∧ ∀ z, disc z → ‖val a z‖ ≤ 1
def Bohr (r : ℝ) := ∀ a, Schur a →
    Summable (fun i => ‖a i‖ * r ^ deg i) ∧ absSum a r ≤ 1
def radius := sSup {r | 0 ≤ r ∧ Bohr r}
def Pos (a : Coeff) := a 0 = 0 ∧ Series a ∧ ∀ z, disc z → (val a z).re ≤ 1

@[simp] lemma mon_zero (z : Point) : mon z 0 = 1 := by simp [mon]
@[simp] lemma deg_zero : deg 0 = 0 := rfl
lemma deg_pos {i : Idx} (hi : i ≠ 0) : 0 < deg i := by
  contrapose! hi
  ext <;> simp [deg] at * <;> omega

def diag (t : ℝ) : Point := (t,t,t)
def scale (t : ℝ) (z : Point) : Point := diag t * z

lemma diag_disc {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) : disc (diag t) := by
  simp [disc, diag, abs_of_nonneg ht, ht']
lemma mon_mul (z w : Point) (i : Idx) : mon (z*w) i = mon z i * mon w i := by
  simp [mon, mul_pow]; ring
lemma mon_diag (t : ℝ) (i : Idx) : mon (diag t) i = ↑(t ^ deg i) := by
  simp [diag, mon, deg, pow_add]
lemma mon_norm {z : Point} (hz : closed z) (i : Idx) : ‖mon z i‖ ≤ 1 := by
  simp only [mon, norm_mul, norm_pow]
  simpa using mul_le_mul (mul_le_mul (pow_le_one₀ (norm_nonneg _) hz.1 (n := i.1))
    (pow_le_one₀ (norm_nonneg _) hz.2.1 (n := i.2.1)) (by positivity) zero_le_one)
    (pow_le_one₀ (norm_nonneg _) hz.2.2 (n := i.2.2)) (by positivity) (by norm_num)
lemma Series.mass {a : Coeff} (ha : Series a) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable fun i => ‖a i‖ * r ^ deg i := by
  simpa only [mon_diag, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hr _)] using (ha _ (diag_disc hr hr')).norm

section Fourier
abbrev Torus := Circle × Circle × Circle
def whole : TopologicalSpace.PositiveCompacts Torus :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
abbrev μ := Measure.haarMeasure whole
local instance : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := whole)⟩
private def pt (x : Torus) : Point := (x.1, x.2.1, x.2.2)
private def X (i : Idx) (x : Torus) := mon (pt x) i
@[simp] private lemma X_zero (x : Torus) : X 0 x = 1 := mon_zero _
@[simp] private lemma X_norm (i : Idx) (x : Torus) : ‖X i x‖ = 1 := by
  simp [X, mon, pt]
@[fun_prop] private lemma X_cts (i : Idx) : Continuous (X i) := by
  unfold X mon pt; fun_prop

private lemma separate (a b : ℕ) (h : ∀ z : Circle, (z : ℂ)^a = (z : ℂ)^b) : a = b := by
  have e := Complex.isPrimitiveRoot_exp (a+b+1) (by omega)
  have aux (z : ℂ) (hz : ‖z‖ = 1) : z^a = z^b := by
    apply h ⟨z, show z ∈ Metric.sphere (0:ℂ) 1 by simp [hz]⟩
  exact e.pow_inj (by omega) (by omega) (aux _ (e.norm'_eq_one (by omega)))

private lemma orth (i j : Idx) :
    (∫ x, X i x * conj (X j x) ∂μ) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst j
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  by_contra hn
  have eq (y : Torus) : X i y = X j y := by
    have hh := integral_mul_left_eq_self (μ := μ) (fun x => X i x * conj (X j x)) y
    have aux (x : Torus) : X i (y*x) * conj (X j (y*x)) =
        X i y * conj (X j y) * (X i x * conj (X j x)) := by
      have mul (k : Idx) : X k (y*x) = X k y * X k x := by
        simp [X, pt, mon, mul_pow]; ring
      rw [mul, mul, map_mul]; ring
    simp_rw [aux, integral_const_mul] at hh
    have he := mul_right_cancel₀ hn (hh.trans (one_mul _).symm)
    have hc : X j y * conj (X j y) = 1 := by
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact mul_right_cancel₀ (by simp [← norm_ne_zero_iff]) (he.trans hc.symm)
  apply h
  refine Prod.ext (separate _ _ fun z => ?_) (Prod.ext (separate _ _ fun z => ?_)
    (separate _ _ fun z => ?_))
  · simpa [X, pt, mon] using eq (z,1,1)
  · simpa [X, pt, mon] using eq (1,z,1)
  · simpa [X, pt, mon] using eq (1,1,z)

private def wave (b : Coeff) (x : Torus) := ∑' i, b i * X i x
private lemma extract {b : Coeff} (hb : Summable fun i => ‖b i‖) (j k : Idx) :
    (∫ x, wave b x * (X k x * conj (X j x)) ∂μ) =
      ∑' i, if i + k = j then b i else 0 := by
  let F (i : Idx) (x : Torus) := b i * (X (i+k) x * conj (X j x))
  have hf (i : Idx) : Integrable (F i) μ :=
    (show Continuous (F i) by unfold F; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs : Summable fun i => ∫ x, ‖F i x‖ ∂μ := by simpa [F] using hb
  have eq (x : Torus) : wave b x * (X k x * conj (X j x)) = ∑' i, F i x := by
    unfold wave
    rw [← tsum_mul_right]
    apply tsum_congr
    intro i
    have hadd : X (i+k) x = X i x * X k x := by simp [X, mon, pow_add]; ring
    unfold F; rw [hadd]; ring
  simp_rw [eq]
  rw [← (hasSum_integral_of_summable_integral_norm hf hs).tsum_eq]
  apply tsum_congr
  intro i
  simp [F, integral_const_mul, orth]

private lemma coeff_est {b : Coeff} (hb : Summable fun i => ‖b i‖) (h0 : b 0 = 0)
    (h : ∀ x, (wave b x).re ≤ 1) (j : Idx) (hj : j ≠ 0) : ‖b j‖ ≤ 2 := by
  have hw : Continuous (wave b) := continuous_tsum
    (f := fun i x => b i * X i x) (fun i => by fun_prop) hb (by simp)
  have int {f : Torus → ℂ} (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e0 : (∫ x, wave b x ∂μ) = 0 := by simpa [h0] using extract hb 0 0
  have e1 : (∫ x, wave b x * conj (X j x) ∂μ) = b j := by simpa using extract hb j 0
  have e2 : (∫ x, wave b x * X j x ∂μ) = 0 := by
    have hn (i : Idx) : i + j ≠ 0 := by simp [hj]
    simpa [hn] using extract hb 0 j
  have e3 : (∫ x, conj (X j x) ∂μ) = 0 := by simpa [Ne.symm hj] using orth 0 j
  let g (x : Torus) := 2 - 2 * (wave b x).re
  let f (x : Torus) := (2:ℂ) * conj (X j x) - wave b x * conj (X j x) -
    conj (wave b x * X j x)
  have bound : ‖∫ x, f x ∂μ‖ ≤ ∫ x, g x ∂μ := by
    apply norm_integral_le_of_norm_le
      ((show Continuous g by unfold g; fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    filter_upwards with x
    have he : f x = (g x : ℂ) * conj (X j x) := by
      unfold f g
      rw [map_mul]
      push_cast
      rw [show (2:ℂ) * ↑(wave b x).re = wave b x + conj (wave b x) by
        apply Complex.ext <;> simp; ring]
      ring
    rw [he, norm_mul, Complex.norm_conj, X_norm, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g x by unfold g; linarith [h x])]
  have hr : (∫ x, (wave b x).re ∂μ) = 0 := by
    change (∫ x, RCLike.re (wave b x) ∂μ) = _
    rw [integral_re (int hw), e0, map_zero]
  have hi : Integrable (fun x => (wave b x).re) μ := (int hw).re
  unfold f g at bound
  rw [integral_sub (int (by fun_prop)) (int (by fun_prop)),
    integral_sub (int (by fun_prop)) (int (by fun_prop)), integral_const_mul,
    e3, integral_conj, e1, e2, integral_sub (integrable_const _) (hi.const_mul _),
    integral_const_mul, hr] at bound
  simpa using bound

theorem Pos.coeff {a : Coeff} (ha : Pos a) (j : Idx) : ‖a j‖ ≤ 2 := by
  by_cases hj : j = 0
  · simp [hj, ha.1]
  have hlim : Tendsto (fun r : ℝ => ‖a j * ↑(r^deg j)‖) (𝓝[<] 1) (𝓝 ‖a j‖) := by
    simpa using (show Continuous (fun r : ℝ => ‖a j * ↑(r^deg j)‖) by
      fun_prop).continuousWithinAt (s := Set.Iio 1) (x := 1) |>.tendsto
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
  let b (i : Idx) := a i * mon (diag r) i
  rw [← mon_diag]
  refine coeff_est (ha.2.1 _ (diag_disc hr.1.le hr.2)).norm (by simp [ha.1]) ?_ j hj
  intro x
  have hd : disc (diag r * pt x) := by
    simp [disc, diag, pt, abs_of_pos hr.1, hr.2]
  simpa only [wave, val, X, mon_mul, mul_assoc] using ha.2.2 _ hd
end Fourier
end Tridisc
