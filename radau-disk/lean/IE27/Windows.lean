module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.Linarith

/-! Endpoint exclusion using products before taking norms. -/
@[expose] public section
namespace IE27
open Finset
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {A B L : E →L[ℂ] E} {x : E} {u : ℂ} {t : ℝ}

/-- A=N/r and u=r/z at an exterior eigenvalue z.
The lower threshold keeps the cancellation between A^k and B. -/
theorem smallWindow (q : ℕ) (hq : 1 < q) (nil : A^q = 0)
    (nontriv : A * B ≠ 0)
    (hx : x ≠ 0) (hu : ‖u‖ < 1) (ht : 0 < t)
    (eig : x = u • A x - (t : ℂ) • B x) :
    1 < t * ∑ k ∈ range q, ‖A^k * B‖ := by
  let a (k : ℕ) := ‖(A^k) x‖
  have step (k : ℕ) :
      a k - a (k+1) ≤ t * ‖A^k * B‖ * ‖x‖ := by
    have e := congrArg (fun y => (A^k) y) eig
    simp only [map_sub,map_smul] at e
    have aux : a k ≤ ‖u‖ * a (k+1) + t * (‖A^k * B‖ * ‖x‖) := by
      unfold a
      calc
        _ = ‖u • (A^k) (A x) - (t : ℂ) • (A^k) (B x)‖ := congrArg norm e
        _ ≤ _ := (norm_sub_le _ _).trans (by
          rw [norm_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg ht.le,
            pow_succ,mul_apply_eq_comp]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
            ((A^k * B).le_opNorm x) ht.le))
    linarith [mul_le_of_le_one_left (show 0 ≤ a (k+1) from norm_nonneg _) hu.le]
  have strict : ∃ k ∈ range q, a k - a (k+1) < t * ‖A^k * B‖ * ‖x‖ := by
    by_cases h : A x = 0
    · refine ⟨1,mem_range.mpr hq,?_⟩
      simp only [a,pow_one,show (1:ℕ)+1=2 from rfl,pow_two,
        mul_apply_eq_comp,h,map_zero,norm_zero,sub_zero]
      exact mul_pos (mul_pos ht (norm_pos_iff.mpr nontriv)) (norm_pos_iff.mpr hx)
    · refine ⟨0,mem_range.mpr (by omega),?_⟩
      simp only [a,pow_zero,one_mul,zero_add,pow_one,one_apply_eq_self]
      have b := norm_sub_le (u • A x) ((t : ℂ) • B x)
      rw [← eig,norm_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg ht.le] at b
      linarith [mul_lt_of_lt_one_left (norm_pos_iff.mpr h) hu,
        mul_le_mul_of_nonneg_left (B.le_opNorm x) ht.le]
  have z := sum_lt_sum (s := range q) (fun k _ => step k) strict
  rw [sum_range_sub',← sum_mul,← mul_sum] at z
  simp only [a,nil,pow_zero,one_apply_eq_self,zero_apply,
    norm_zero,sub_zero] at z
  exact lt_of_mul_lt_mul_right (by rwa [one_mul]) (norm_nonneg x)

/-- Upper exclusion retains the product L A. -/
theorem largeWindow (hx : x ≠ 0) (hu : ‖u‖ < 1) (ht : 0 < t)
    (hn : L * A ≠ 0)
    (eig : (t : ℂ) • x = u • (L * A) x - L x) :
    t < ‖L * A‖ + ‖L‖ := by
  have b := norm_sub_le (u • (L * A) x) (L x)
  rw [← eig,norm_smul,Complex.norm_real,Real.norm_of_nonneg ht.le,norm_smul] at b
  apply lt_of_mul_lt_mul_right _ (norm_nonneg x)
  rw [add_mul]
  exact b.trans_lt (add_lt_add_of_lt_of_le
    ((mul_le_mul_of_nonneg_left ((L * A).le_opNorm x) (norm_nonneg u)).trans_lt
      (mul_lt_of_lt_one_left (mul_pos (norm_pos_iff.mpr hn) (norm_pos_iff.mpr hx)) hu))
    (L.le_opNorm x))

end IE27
