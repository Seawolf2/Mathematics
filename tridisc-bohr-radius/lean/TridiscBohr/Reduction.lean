module
public import TridiscBohr.Series
@[expose] public section
noncomputable section
open Filter Topology Finset
open scoped ComplexConjugate
namespace Tridisc

def mass (s : Finset Idx) (a : Coeff) (r : ℝ) := ∑ i ∈ s, ‖a i‖ * r ^ deg i
def poly (s : Finset Idx) (a : Coeff) (z : Point) := ∑ i ∈ s, a i * mon z i
def supported (s : Finset Idx) (a : Coeff) := ∀ i, i ∉ s → a i = 0

theorem bohr_iff {r : ℝ} (hr : 0 ≤ r) :
    Bohr r ↔ ∀ a, Schur a → ∀ s, mass s a r ≤ 1 := by
  constructor
  · intro h a ha s
    exact ((h a ha).1.sum_le_tsum s (fun _ _ => by positivity)).trans (h a ha).2
  intro h a ha
  have hs := summable_of_sum_le (f := fun i => ‖a i‖ * r^deg i)
    (fun i => by dsimp; positivity) (h a ha)
  exact ⟨hs, le_of_tendsto hs.hasSum (Eventually.of_forall (h a ha))⟩

theorem zero_bohr : Bohr 0 := by
  apply (bohr_iff le_rfl).2
  intro a ha s
  have h := ha.2 0 (by simp [disc])
  have hm (i : Idx) : mon 0 i = if i = 0 then 1 else 0 := by
    change mon (diag 0) i = _
    rw [mon_diag]
    split_ifs with hi
    · simp [hi]
    simp [(deg_pos hi).ne']
  simp [val, hm] at h
  unfold mass
  by_cases hs : (0:Idx) ∈ s
  · rw [sum_eq_single_of_mem 0 hs]
    · simpa
    intro i _ hi
    simp [(deg_pos hi).ne']
  rw [sum_eq_zero]
  · norm_num
  intro i hi
  simp [(deg_pos (show i ≠ 0 by rintro rfl; contradiction)).ne']

lemma mass_mono {r t : ℝ} (hr : 0 ≤ r) (ht : r ≤ t) (s : Finset Idx) (a : Coeff) :
    mass s a r ≤ mass s a t := by
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr ht _) (norm_nonneg _)

theorem bohr_le_one {r : ℝ} (hr : 0 ≤ r) (h : Bohr r) : r ≤ 1 := by
  let j : Idx := (1,0,0)
  let a : Coeff := fun i => if i = j then 1 else 0
  have ha : Schur a := by
    constructor
    · intro z _
      exact (hasSum_sum_of_ne_finset_zero (s := {j}) (f := fun i => a i * mon z i)
        (fun i hi => by simp_all [a])).summable
    intro z hz
    simpa [val, a, j, mon] using hz.1.le
  simpa [mass, a, j, deg] using (bohr_iff hr).1 h a ha {j}

private lemma phase (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ u * z = ↑‖z‖ := by
  by_cases h : z = 0
  · exact ⟨1, by simp, by simp [h]⟩
  exact ⟨↑‖z‖ / z, by simp [norm_ne_zero_iff.mpr h], div_mul_cancel₀ _ h⟩

theorem pos_to_bohr {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ a, Pos a → ∀ s, mass s a r ≤ 1) : Bohr r := by
  apply (bohr_iff hr).2
  intro a ha s
  obtain ⟨u, hu, h0⟩ := phase (a 0)
  have hc : ‖a 0‖ ≤ 1 := by simpa [mass] using (bohr_iff le_rfl).1 zero_bohr a ha {0}
  suffices hh : ∀ d : ℝ, 1 - ‖a 0‖ < d → mass s a r ≤ ‖a 0‖ + d by
    by_contra! hn
    linarith [hh ((mass s a r + 1)/2 - ‖a 0‖) (by linarith)]
  intro d hd
  have hd0 : 0 < d := by linarith
  let b : Coeff := fun i => (↑d : ℂ)⁻¹ * (u * a i - if i = 0 then ↑‖a 0‖ else 0)
  have hb (z : Point) (hz : disc z) :
      HasSum (fun i => b i * mon z i) ((↑d : ℂ)⁻¹ * (u * val a z - ↑‖a 0‖)) := by
    have H := (((ha.1 z hz).hasSum.mul_left u).sub
      (hasSum_ite_eq (0:Idx) (↑‖a 0‖ : ℂ))).mul_left (↑d : ℂ)⁻¹
    unfold val
    convert H using 1
    ext1 i
    by_cases hi : i = 0
    · simp [hi, b]
    simp [b, hi, mul_assoc]
  have hp : Pos b := by
    refine ⟨by simp [b, h0], fun z hz => (hb z hz).summable, fun z hz => ?_⟩
    unfold val
    rw [(hb z hz).tsum_eq, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, inv_mul_le_iff₀ hd0,
      Complex.sub_re, Complex.ofReal_re]
    have H := (Complex.re_le_norm (u * val a z)).trans
      (show ‖u * val a z‖ ≤ 1 by simpa [hu] using ha.2 z hz)
    linarith
  have H := mul_le_mul_of_nonneg_left (h b hp (s.erase 0)) hd0.le
  unfold mass at H
  rw [mul_sum, mul_one] at H
  have he : mass (s.erase 0) a r ≤ d := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) H
    intro i hi
    simp [b, (mem_erase.mp hi).1, hu, abs_of_pos hd0]
    field_simp
  by_cases hs : (0:Idx) ∈ s
  · unfold mass
    rw [← add_sum_erase _ _ hs, deg_zero, pow_zero, mul_one]
    exact add_le_add_right he _
  rw [erase_eq_of_notMem hs] at he
  exact he.trans (le_add_of_nonneg_left (norm_nonneg _))

lemma polynomial {s : Finset Idx} {b : Coeff} (hs : supported s b) :
    Series b ∧ ∀ z, val b z = poly s b z := by
  have h (z : Point) : HasSum (fun i => b i * mon z i) (poly s b z) :=
    hasSum_sum_of_ne_finset_zero (fun i hi => by simp [hs i hi])
  exact ⟨fun z _ => (h z).summable, fun z => (h z).tsum_eq⟩

lemma poly_bound (s : Finset Idx) (b : Coeff) {z : Point} (hz : closed z) :
    ‖poly s b z‖ ≤ ∑ i ∈ s, ‖b i‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (mon_norm hz _)

private lemma tangent {w : ℂ} {e : ℝ} (he : 0 < e)
    (h : e * ‖w‖^2 ≤ 2 * w.re) : ‖1 - (e:ℂ)*w‖ ≤ 1 := by
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  have h' : ‖1 - (e:ℂ)*w‖^2 ≤ 1 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [mul_le_mul_of_nonneg_left h he.le]
  nlinarith

def tangentPoly (s : Finset Idx) (b : Coeff) (D c B : ℝ) : Coeff :=
  let e : ℝ := (2 * (c-D)) / (B^2 + 1)
  fun i => if i ∈ s then
    (if i = 0 then 1 - (e:ℂ)*c else 0) + (e:ℂ)*b i else 0

/-- A failed one-sided test gives an actual Schur polynomial on the same box. -/
theorem witness {s : Finset Idx} (hs : (0:Idx) ∈ s) {b : Coeff} (hb : b 0 = 0)
    {D r : ℝ} (hD : 0 ≤ D) (hp : ∀ z, disc z → (poly s b z).re ≤ D)
    {c B : ℝ} (hc : D < c) (hm' : c < mass s b r) (hB : c + ∑ i ∈ s, ‖b i‖ ≤ B) :
    let a := tangentPoly s b D c B
    supported s a ∧ Schur a ∧ 1 < mass s a r := by
  have hc0 : 0 ≤ c := by linarith
  let e : ℝ := (2 * (c-D)) / (B^2 + 1)
  have he : 0 < e := div_pos (by linarith) (by positivity)
  have heq : e * (B^2+1) = 2 * (c-D) := div_mul_cancel₀ _ (by positivity)
  let a : Coeff := fun i => if i ∈ s then
    (if i = 0 then 1 - (e:ℂ)*c else 0) + (e:ℂ)*b i else 0
  have hs' : supported s a := by intro i hi; simp [a, hi]
  change supported s a ∧ Schur a ∧ 1 < mass s a r
  refine ⟨hs', ⟨(polynomial hs').1, fun z hz => ?_⟩, ?_⟩
  · have ha : poly s a z = 1 - (e:ℂ)*((c:ℂ) - poly s b z) := by
      calc
        _ = ∑ i ∈ s, ((if i = 0 then 1 - (e:ℂ)*c else 0) +
            (e:ℂ)*(b i * mon z i)) := by
              apply sum_congr rfl
              intro i hi
              by_cases hi' : i = 0
              · simp [a, hi', hs]
              simp [a, hi, hi', mul_assoc]
        _ = _ := by simp [sum_add_distrib, hs, ← mul_sum, poly]; ring
    rw [(polynomial hs').2 z, ha]
    apply tangent he
    have hn : ‖(c:ℂ) - poly s b z‖ ≤ B :=
      (norm_sub_le _ _).trans ((add_le_add (by simp [abs_of_nonneg hc0])
        (poly_bound _ _ ⟨hz.1.le,hz.2.1.le,hz.2.2.le⟩)).trans hB)
    have hk := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) he.le
    rw [Complex.sub_re, Complex.ofReal_re]
    linarith [hp z hz]
  have hm : mass (s.erase 0) a r = e * mass s b r := by
    unfold mass
    rw [← add_sum_erase s (fun i => ‖b i‖ * r^deg i) hs, hb, norm_zero, zero_mul, zero_add,
      mul_sum]
    apply sum_congr rfl
    intro i hi
    simp [a, (mem_erase.mp hi).1, (mem_erase.mp hi).2, abs_of_pos he, mul_assoc]
  unfold mass
  rw [← add_sum_erase _ _ hs, deg_zero, pow_zero, mul_one]
  unfold mass at hm
  rw [hm]
  have hx : 1 - e*c ≤ ‖a 0‖ := by
    simpa [a, hs, hb, Complex.mul_re] using Complex.re_le_norm (a 0)
  unfold mass at hm'
  nlinarith

end Tridisc
