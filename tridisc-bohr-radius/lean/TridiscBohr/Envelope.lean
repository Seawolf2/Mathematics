module
public import TridiscBohr.Bounds
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Tridisc

def values (r : ℝ) : Set ℝ := {y | ∃ a, Pos a ∧ ∃ s, y = mass s a r}
def envelope (r : ℝ) := sSup (values r)
def major (r : ℝ) := 2 * (1-r)⁻¹ ^ 3

lemma zero_val (r : ℝ) : 0 ∈ values r :=
  ⟨0, ⟨rfl, by intro z _; simp, by intro z _; simp [val]⟩, ∅, by simp [mass]⟩
lemma val_bdd {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) : major r ∈ upperBounds (values r) := by
  rintro _ ⟨a,ha,s,rfl⟩
  refine le_trans ?_ (((geo hr hr').summable.sum_le_tsum s (fun i _ => by positivity)).trans_eq
    (geo hr hr').tsum_eq)
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha.coeff i) (by positivity)
lemma env_le {r c : ℝ} (h : ∀ a, Pos a → ∀ s, mass s a r ≤ c) : envelope r ≤ c := by
  apply csSup_le ⟨0,zero_val r⟩
  rintro _ ⟨a,ha,s,rfl⟩
  exact h a ha s
lemma mass_le {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {a : Coeff} (ha : Pos a)
    (s : Finset Idx) : mass s a r ≤ envelope r :=
  le_csSup (s := values r) ⟨_,val_bdd hr hr'⟩ ⟨a,ha,s,rfl⟩
lemma env_nn {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) : 0 ≤ envelope r :=
  le_csSup (s := values r) ⟨_,val_bdd hr hr'⟩ (zero_val r)

lemma env_mod {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < 1) :
    envelope s ≤ envelope r + (major s - major r) := by
  apply env_le
  intro a ha u
  have hs' := hr.trans hrs
  have hd (i : Idx) : 0 ≤ 2*s^deg i - 2*r^deg i := by
    have := pow_le_pow_left₀ hr hrs (deg i)
    linarith
  have hsum := (geo hs' hs).sub (geo hr (hrs.trans_lt hs))
  have hg := (hsum.summable.sum_le_tsum u (fun i _ => hd i)).trans_eq hsum.tsum_eq
  refine le_trans ?_ (add_le_add (mass_le hr (hrs.trans_lt hs) ha u) hg)
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  nlinarith [ha.coeff i, pow_le_pow_left₀ hr hrs (deg i)]

lemma env_mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < 1) :
    envelope r ≤ envelope s := env_le fun a ha u =>
  (mass_mono hr hrs u a).trans (mass_le (hr.trans hrs) hs ha u)

lemma env_scale {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < 1) (hs' : 0 < s) :
    envelope r ≤ (r/s) * envelope s := by
  apply env_le
  intro a ha u
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass_le hs'.le hs ha u) (by positivity))
  unfold mass
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : i = 0
  · simp [hi,ha.1]
  have h := pow_le_of_le_one (div_nonneg hr hs'.le) ((div_le_one hs').2 hrs) (deg_pos hi).ne'
  calc
    _ = (r / s)^deg i * (‖a i‖ * s^deg i) := by rw [div_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

lemma major_cts {r : ℝ} (hr : r < 1) : ContinuousAt major r := by
  have h : 1-r ≠ 0 := sub_ne_zero.mpr hr.ne'
  unfold major
  fun_prop

lemma env_cts : ContinuousOn envelope (Set.Ico 0 1) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε he
  obtain ⟨δ,hd,h⟩ := Metric.continuousAt_iff.mp (major_cts hx.2) ε he
  refine ⟨δ,hd,fun y hy hxy => ?_⟩
  apply lt_of_le_of_lt _ (h hxy)
  simp only [Real.dist_eq]
  rcases le_total x y with h'|h'
  · rw [abs_of_nonneg (sub_nonneg.mpr (env_mono hx.1 h' hy.2))]
    exact le_trans (by linarith [env_mod hx.1 h' hy.2]) (le_abs_self _)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (env_mono hy.1 h' hx.2)), abs_sub_comm]
  exact le_trans (by linarith [env_mod hy.1 h' hx.2]) (le_abs_self _)

lemma env_zero : envelope 0 = 0 := by
  refine le_antisymm (env_le fun a ha s => ?_) (env_nn le_rfl zero_lt_one)
  unfold mass
  apply sum_nonpos
  intro i _
  by_cases hi : i = 0
  · simp [hi,ha.1]
  simp [(deg_pos hi).ne']

lemma env_large : 1 < envelope (9/10) := by
  let j : Idx := (1,0,0)
  let k : Idx := (2,0,0)
  let s : Finset Idx := {j,k}
  let a : Coeff := fun i => if i = j then 4/3 else if i = k then -(1/3) else 0
  have hj : j ≠ k := by decide
  have hs : supported s a := by
    intro i hi
    simp [s] at hi
    simp [a,hi]
  have ha : Pos a := by
    refine ⟨by simp [a,show (0:Idx) ≠ j by decide,show (0:Idx) ≠ k by decide],(polynomial hs).1,fun z hz => ?_⟩
    have hh := pow_le_pow_left₀ (norm_nonneg _) hz.1.le 2
    rw [Complex.sq_norm, Complex.normSq_apply] at hh
    rw [(polynomial hs).2]
    simp only [poly,s,sum_insert (show j ∉ ({k}:Finset Idx) by simp [hj]),sum_singleton]
    norm_num [a,Ne.symm hj,mon,j,k,Complex.mul_re,Complex.div_re,pow_two]
    nlinarith [sq_nonneg (z.1.re - 1)]
  have hm : 1 < mass s a (9/10) := by
    norm_num [mass,s,j,k,a,deg,norm_div]
  exact hm.trans_le (mass_le (by norm_num) (by norm_num) ha s)

end Tridisc
