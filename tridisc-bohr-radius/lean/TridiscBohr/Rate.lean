module
public import TridiscBohr.Bracket
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Tridisc

theorem width {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    upper n - lower n t ≤ 1 - t + 2 * tail n t + 4 * err n := by
  have h := loss_ge n ht ht'
  have h1 : 0 ≤ loss n t - t := by linarith
  have h2 : 0 < loss n t := by linarith
  have h3 := (adjacent hn).2.1
  have h4 := mul_le_of_le_one_right h1 h3
  have h5 : (loss n t - t) * (upper n - err n) / loss n t ≤ loss n t - t :=
    (div_le_iff₀ h2).2 (h4.trans (le_mul_of_one_le_right h1 h))
  have he : upper n - lower n t = err n +
      (loss n t - t) * (upper n - err n) / loss n t := by
    unfold lower; field_simp; ring
  rw [he]
  unfold loss at *
  linarith

lemma tail_simple (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    tail n t ≤ 6 * (1-t)⁻¹ ^ 3 * t^n := by
  have h := pow_le_one₀ (n := n) ht ht'.le
  have hp := pow_nonneg ht n
  have h1 : 0 < 1-t := by linarith
  have h2 : 1 - (1-t^n)^3 ≤ 3*t^n := by
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (t^n))]
  have hg : (∑ k ∈ range n, t^k) = (1-t)⁻¹ * (1-t^n) := by
    rw [geom_sum_eq ht'.ne, show t - 1 = -(1-t) by ring]
    field_simp
    ring
  unfold tail
  rw [hg,mul_pow]
  linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ (1-t)⁻¹ ^ 3 by positivity)]

lemma block_decay {k : ℕ} (hk : 0 < k) :
    (1 - 1/(k:ℝ))^k ≤ 1/2 := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by positivity
  have h : 0 ≤ 1 - 1/(k:ℝ) := sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hk1
    |>.trans (by norm_num))
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/k by linarith [one_div_pos.mpr hk0]) k
  rw [mul_one_div_cancel hk0.ne'] at hb
  have hx : (1 - 1/(k:ℝ))^k * (1 + 1/(k:ℝ))^k ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg h (by positivity)) (by nlinarith [sq_nonneg (1/(k:ℝ))])
  linarith [mul_le_mul_of_nonneg_left hb (pow_nonneg h k)]

def level (b : ℕ) := 2^b * (4*b+6)
def factor (b : ℕ) : ℝ := 1 - 1 / (2:ℝ)^b

theorem rate (b : ℕ) :
    lower (level b) (factor b) ≤ radius ∧ radius < upper (level b) ∧
    upper (level b) - lower (level b) (factor b) ≤ 2 / (2:ℝ)^b := by
  have hk : 0 < (2:ℕ)^b := by positivity
  have hn : 0 < level b := by unfold level; positivity
  have ht : 0 ≤ factor b := sub_nonneg.mpr ((div_le_one (by positivity : 0 < (2:ℝ)^b)).2
    (one_le_pow₀ (by norm_num)))
  have ht' : factor b < 1 := by unfold factor; exact sub_lt_self _ (by positivity)
  have h := bracket hn ht ht'
  refine ⟨h.2.1,h.2.2,(width hn ht ht').trans ?_⟩
  have hD : factor b ^ level b ≤ 1 / (64 * ((2:ℝ)^b)^4) := by
    have hd : factor b ^ (2^b) ≤ 1/2 := by simpa [factor] using block_decay hk
    unfold level
    rw [pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg ht _) hd (4*b+6)).trans_eq ?_
    rw [one_div,inv_pow,pow_add,pow_mul' (2:ℝ)]
    norm_num
    ring
  have hs := (tail_simple (level b) ht ht').trans (mul_le_mul_of_nonneg_left hD
    (by have : 0 < 1 - factor b := by linarith
        positivity))
  have he : err (level b) ≤ 1 / (6 * (2:ℝ)^b) := by
    unfold err level
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [show 0 ≤ (2:ℝ)^b * b by positivity])
  have hs' : tail (level b) (factor b) ≤ 3 / (32 * (2:ℝ)^b) := by
    refine hs.trans_eq ?_
    unfold factor
    rw [sub_sub_cancel]
    field_simp
    ring
  unfold factor at *
  linarith [show 0 < 1 / (2:ℝ)^b by positivity,
    show 3 / (32 * (2:ℝ)^b) = 3/32 * (1 / (2:ℝ)^b) by ring,
    show 1 / (6 * (2:ℝ)^b) = 1/6 * (1 / (2:ℝ)^b) by ring,
    show 2 / (2:ℝ)^b = 2 * (1 / (2:ℝ)^b) by ring]

end Tridisc
