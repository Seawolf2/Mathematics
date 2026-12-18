module
public import TR03.Counting
@[expose] public section
noncomputable section
namespace TR03
open Finset

theorem dichotomy {μ : ℕ → ℝ} {n m : ℕ} (hp : ∀ i, 0 < μ i) (hm : Antitone μ)
    (mp : 0 < m) (mn : 4*m ≤ n) (h : ∑ i ∈ range n, μ i/(1+μ i) ≤ (m:ℝ)) :
    (∑ i ∈ Ico (2*m) (n/2), μ i) ≤ 4*√(m:ℝ) ∨
    ∃ j : ℕ, j < m ∧ ∑ i ∈ Ico j n, μ i ≤ 4*√(m:ℝ)*((m:ℝ)-j) := by
  let s := √(m:ℝ)
  have mp' : (1:ℝ) ≤ m := by exact_mod_cast mp
  have sq : s^2 = (m:ℝ) := Real.sq_sqrt (by positivity)
  have sp : 1 ≤ s := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  let p := fun i => μ i/(1+μ i)
  have pn (i) : 0 ≤ p i := div_nonneg (hp i).le (by linarith [hp i])
  have ex : ∃ j : ℕ, m ≤ j ∨ μ j ≤ s := ⟨m,Or.inl le_rfl⟩
  let j := Nat.find ex
  have jm : j ≤ m := Nat.find_min' ex (Or.inl le_rfl)
  have jp : (j:ℝ) ≤ m := by exact_mod_cast jm
  have lead : (j:ℝ)*s/(1+s) ≤ ∑ i ∈ range j, p i := by
    have e : (j:ℝ)*s/(1+s) = ∑ _ ∈ range j, s/(1+s) := by simp [mul_div_assoc]
    rw [e]
    apply sum_le_sum
    intro i hi
    have lt : s < μ i := lt_of_not_ge (fun t => Nat.find_min ex (mem_range.mp hi) (Or.inr t))
    apply (div_le_div_iff₀ (by linarith) (by linarith : 0 < 1+μ i)).mpr
    linarith
  have tail : ∑ i ∈ Ico j n, p i ≤ (m:ℝ)-j+s := by
    have e := sum_range_add_sum_Ico p (show j ≤ n by omega)
    have lower : (j:ℝ)-s ≤ (j:ℝ)*s/(1+s) := by
      apply (le_div_iff₀ (by linarith : 0 < 1+s)).mpr
      linarith
    change ∑ i ∈ range n, p i ≤ (m:ℝ) at h
    linarith
  by_cases r : (m:ℝ)-j < s
  · left
    have one : μ (2*m) ≤ 1 := by
      by_contra! l
      have less : ∑ _ ∈ range (2*m), (1/2:ℝ) < ∑ i ∈ range (2*m), p i := by
        apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
        intro i hi
        have t := l.trans_le (hm (mem_range.mp hi).le)
        exact (lt_div_iff₀ (by linarith : 0 < 1+μ i)).mpr (by linarith)
      have e := sum_le_sum_of_subset_of_nonneg
        (range_mono (show 2*m ≤ n by omega)) (fun i _ _ => pn i)
      simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at less
      change ∑ i ∈ range n, p i ≤ (m:ℝ) at h
      linarith
    calc
      _ ≤ ∑ i ∈ Ico (2*m) (n/2), 2*p i := by
        apply sum_le_sum
        intro i hi
        have e := (hm (mem_Ico.mp hi).1).trans one
        unfold p
        rw [← mul_div_assoc,le_div_iff₀ (by linarith [hp i] : 0 < 1+μ i)]
        nlinarith [hp i]
      _ ≤ _ := by
        rw [← mul_sum]
        have e := sum_le_sum_of_subset_of_nonneg
          (Ico_subset_Ico (show j ≤ 2*m by omega) (show n/2 ≤ n by omega))
          (fun i _ _ => pn i)
        change _ ≤ 4*s
        linarith
  · have jm' : j < m := lt_of_le_of_ne jm (by intro e; rw [e] at r; linarith)
    have uj : μ j ≤ s := (Nat.find_spec ex).resolve_left (not_le.mpr jm')
    refine Or.inr ⟨j,jm',?_⟩
    calc
      _ ≤ ∑ i ∈ Ico j n, (1+s)*p i := by
        apply sum_le_sum
        intro i hi
        have e := (hm (mem_Ico.mp hi).1).trans uj
        unfold p
        rw [← mul_div_assoc,le_div_iff₀ (by linarith [hp i] : 0 < 1+μ i)]
        nlinarith [hp i]
      _ ≤ _ := by
        rw [← mul_sum]
        change _ ≤ 4*s*((m:ℝ)-j)
        have e := mul_le_mul_of_nonneg_left tail (show 0 ≤ 1+s by linarith)
        nlinarith [mul_nonneg (sub_nonneg.mpr sp) (sub_nonneg.mpr jp)]

end TR03
