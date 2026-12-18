module
public import Nystrom.Analysis

@[expose] public section
noncomputable section
namespace Nystrom
open Filter

def param (t : ℝ) := √((5*t-3)/(t+1))
def partA (x : ℝ) := (x-1)^2/(x^2+3)
def partB (x : ℝ) := (x^2-4*x+7)/(3-x)

theorem param_bounds {t : ℝ} (ht : 1 < t) :
    1 < param t ∧ param t < 3 ∧ (param t)^2 * (t+1) = 5*t-3 := by
  have hn : 0 < t+1 := by linarith
  unfold param
  refine ⟨(Real.lt_sqrt (by norm_num)).mpr ((lt_div_iff₀ hn).mpr (by linarith)),
    (Real.sqrt_lt' (by norm_num)).mpr ((div_lt_iff₀ hn).mpr (by linarith)),?_⟩
  rw [Real.sq_sqrt (div_nonneg (by linarith) hn.le),div_mul_cancel₀ _ hn.ne']

theorem factor {t : ℝ} (ht : 1 < t) :
    1 - ratio t = partA (param t) * partB (param t) / 6 := by
  let q := param t
  obtain ⟨l,u,e⟩ := param_bounds ht
  change q^2 * (t+1) = 5*t-3 at e
  have tq : 0 < 3-q := by unfold q; linarith
  have tt : 0 < t := by linarith
  have ss : √((t+1)*(5*t-3)) = (t+1)*q := by
    have h : (t+1)*(5*t-3) = ((t+1)*q)^2 := by linear_combination -(t+1)*e
    have hq : 0 < q := by unfold q; linarith
    rw [h,Real.sqrt_sq (by positivity)]
  have f : sharp t = 4/(3-q) := by
    unfold sharp
    rw [ss]
    field_simp
    linarith only [e]
  have hq : 0 < 5-q^2 := by
    apply pos_of_mul_pos_left _ (by linarith : 0 ≤ t+1)
    linarith only [e]
  have te : t = (3+q^2)/(5-q^2) := by
    apply (eq_div_iff hq.ne').mpr
    linarith only [e]
  rw [← (ratio_exact ht).1,f]
  change 1 - 4/(3-q)/volume t = partA q * partB q / 6
  rw [te]
  unfold volume partA partB
  field_simp
  ring

theorem decreasing : StrictAntiOn ratio (Set.Ioi 1) := by
  intro t ht s hs hts
  change 1 < t at ht
  change 1 < s at hs
  let x := param t
  let y := param s
  have lx : 1 < x := (param_bounds ht).1
  have uy : y < 3 := (param_bounds hs).2.1
  have xy : x < y := by
    exact Real.sqrt_lt_sqrt (div_nonneg (by linarith) (by linarith))
      ((div_lt_div_iff₀ (by linarith : 0 < t+1) (by linarith : 0 < s+1)).mpr (by linarith))
  have ea : partA x < partA y := by
    unfold partA
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    have p : 0 < 2*x*y+2*x+2*y-6 := by nlinarith
    linarith only [mul_pos (sub_pos.mpr xy) p]
  have eb : partB x < partB y := by
    unfold partB
    apply (div_lt_div_iff₀ (by linarith) (by linarith)).mpr
    have p : 0 < 4-(3-x)*(3-y) := by nlinarith
    linarith only [mul_pos (sub_pos.mpr xy) p]
  have bx : 0 < partB x := div_pos (by nlinarith [sq_nonneg (x-2)]) (by linarith)
  have ay : 0 < partA y := div_pos (sq_pos_of_pos (by linarith)) (by positivity)
  have m := (mul_lt_mul_of_pos_right ea bx).trans (mul_lt_mul_of_pos_left eb ay)
  change partA (param t)*partB (param t) < partA (param s)*partB (param s) at m
  linarith only [factor ht,factor hs,m]

theorem ratio_lower {t : ℝ} (ht : 1 < t) : (3+√5)/6 < ratio t := by
  have h : 1 < t+1 := by linarith
  refine lt_of_le_of_lt ?_ (decreasing ht h (by linarith : t < t+1))
  apply le_of_tendsto limit_infty
  filter_upwards [eventually_gt_atTop (t+1)] with x hx
  exact (decreasing h (h.trans hx) hx).le

end Nystrom
