module
public import TridiscBohr.Equation
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Tridisc

/-- The original formulation with a holomorphic function and its given expansion. -/
def HolBohr (r : ℝ) :=
  ∀ (f : Point → ℂ) (a : Coeff), DifferentiableOn ℂ f {z | disc z} →
    (∀ z, disc z → HasSum (fun i => a i * mon z i) (f z)) →
    (∀ z, disc z → ‖f z‖ ≤ 1) →
    Summable (fun i => ‖a i‖ * r^deg i) ∧ absSum a r ≤ 1

lemma to_hol {r : ℝ} (h : Bohr r) : HolBohr r := by
  intro f a _ hs hf
  exact h a ⟨fun z hz => (hs z hz).summable, fun z hz => by
    unfold val; rw [(hs z hz).tsum_eq]; exact hf z hz⟩

lemma diff_poly (s : Finset Idx) (a : Coeff) : Differentiable ℂ (poly s a) := by
  unfold poly mon
  fun_prop

lemma hol_bound {s : Finset Idx} {a : Coeff} (hs : supported s a) (ha : Schur a)
    {r : ℝ} (hr : 0 ≤ r) (h : HolBohr r) : mass s a r ≤ 1 := by
  have H := h (poly s a) a (diff_poly _ _).differentiableOn
    (fun z hz => by rw [← (polynomial hs).2]; exact (ha.1 z hz).hasSum)
    (fun z hz => by rw [← (polynomial hs).2]; exact ha.2 z hz)
  exact (H.1.sum_le_tsum s (fun _ _ => by positivity)).trans H.2

theorem eq_iff {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Equation r ↔ envelope r = 1 := by
  constructor
  · exact fun h => tendsto_nhds_unique (panel_limit hr hr') h.2.2
  intro h
  exact ⟨hr,hr',h ▸ panel_limit hr hr'⟩

theorem root_exists : ∃ r, Equation r := by
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 9/10)
    (env_cts.mono (show Set.Icc (0:ℝ) (9/10) ⊆ Set.Ico 0 1 from
      fun _ h => ⟨h.1,h.2.trans_lt (by norm_num)⟩))
    (show (1:ℝ) ∈ Set.Icc (envelope 0) (envelope (9/10)) by
      rw [env_zero]; exact ⟨zero_le_one, env_large.le⟩)
  exact ⟨r,(eq_iff hr.1 (hr.2.trans_lt (by norm_num))).mpr he⟩

lemma root_pos {k : ℝ} (hk : Equation k) : 0 < k := by
  have h := (eq_iff hk.1 hk.2.1).mp hk
  exact lt_of_le_of_ne hk.1 (fun he => by rw [← he,env_zero] at h; norm_num at h)

theorem root_lower {k : ℝ} (hk : Equation k) : Bohr k := by
  apply pos_to_bohr hk.1
  intro a ha s
  exact (mass_le hk.1 hk.2.1 ha s).trans_eq ((eq_iff hk.1 hk.2.1).mp hk)

theorem beyond {k r : ℝ} (hk : Equation k) (hr : k < r) (hr' : r < 1) :
    1 < envelope r := by
  have hp := hk.1.trans_lt hr
  have h := env_scale hk.1 hr.le hr' hp
  rw [(eq_iff hk.1 hk.2.1).mp hk] at h
  by_contra! hle
  have hl : 0 ≤ k/r := div_nonneg hk.1 hp.le
  exact ((div_lt_one hp).2 hr).not_ge (h.trans (mul_le_of_le_one_right hl hle))

theorem eventual_failure {k r : ℝ} (hk : Equation k) (hr : k < r) (hr' : r < 1) :
    ∀ᶠ n in atTop, ¬ Test n r := by
  filter_upwards [eventually_gt_atTop 0, (panel_limit (hk.1.trans hr.le) hr').eventually
    (lt_mem_nhds (beyond hk hr hr'))] with n hn h
  exact fun ht => h.not_ge ((test_iff hn r).1 ht)

theorem sharp {k r : ℝ} (hk : Equation k) (hr : k < r) :
    ∀ᶠ n in atTop, ∃ a, supported (box n) a ∧ Schur a ∧ 1 < mass (box n) a r := by
  obtain ⟨s,hs,h⟩ := exists_between (lt_min hr hk.2.1)
  filter_upwards [eventually_gt_atTop 0, eventual_failure hk hs (lt_min_iff.mp h).2]
    with n hn hf
  have h0 := hk.1.trans hs.le
  obtain ⟨a,hb,ha,hv⟩ := fail_witness hn h0 hf
  exact ⟨a,hb,ha,hv.trans_le (mass_mono h0 (lt_min_iff.mp h).1.le _ _)⟩

theorem root_greatest {k : ℝ} (hk : Equation k) :
    IsGreatest {r | 0 ≤ r ∧ HolBohr r} k := by
  refine ⟨⟨hk.1,to_hol (root_lower hk)⟩,?_⟩
  rintro r ⟨hr,h⟩
  by_contra! hlt
  obtain ⟨n,a,hs,ha,hv⟩ := (sharp hk hlt).exists
  exact hv.not_ge (hol_bound hs ha hr h)

theorem root_radius {k : ℝ} (hk : Equation k) : radius = k := by
  have h : IsGreatest {r | 0 ≤ r ∧ Bohr r} k :=
    ⟨⟨hk.1,root_lower hk⟩,fun _ hr => (root_greatest hk).2 ⟨hr.1,to_hol hr.2⟩⟩
  exact h.csSup_eq

theorem exact_radius : Equation radius ∧ 0 < radius ∧ Bohr radius ∧
    IsGreatest {r | 0 ≤ r ∧ HolBohr r} radius ∧
    (∀ r, Equation r ↔ r = radius) := by
  obtain ⟨k,hk⟩ := root_exists
  have h : Equation radius := (root_radius hk).symm ▸ hk
  exact ⟨h,root_pos h,root_lower h,root_greatest h,fun _ =>
    ⟨fun he => (root_radius he).symm,fun he => he.symm ▸ h⟩⟩

/-- Each failed inequality is witnessed by a polynomial with a specified finite support. -/
theorem extremizing_sequence :
    ∃ (a : ℕ → Coeff) (m : ℕ → ℕ),
      ∀ j, supported (box (m j)) (a j) ∧ Schur (a j) ∧
        1 < mass (box (m j)) (a j) (radius + 1 / ((j:ℝ) + 1)) := by
  have hw (j : ℕ) := (sharp exact_radius.1
    (show radius < radius + 1 / ((j:ℝ) + 1) by
      exact lt_add_of_pos_right _ (by positivity))).exists
  choose m a ha using hw
  exact ⟨a,m,ha⟩

end Tridisc
