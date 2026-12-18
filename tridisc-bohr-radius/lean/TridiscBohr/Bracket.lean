module
public import TridiscBohr.Exact
@[expose] public section
noncomputable section
open Filter Topology
open scoped Classical
namespace Tridisc

/-- First failed test, with n+1 as the sentinel. -/
def stop (n j : ℕ) := n < j ∨ ¬ Test n (j / (n:ℝ))
lemma stops (n : ℕ) : ∃ j, stop n j := ⟨n+1,Or.inl (by omega)⟩
def index (n : ℕ) := Nat.find (stops n)
def upper (n : ℕ) : ℝ := index n / (n:ℝ)
def lower (n : ℕ) (t : ℝ) := t * (upper n - err n) / loss n t

lemma adjacent {n : ℕ} (hn : 0 < n) :
    0 ≤ upper n - err n ∧ upper n - err n ≤ 1 ∧ Test n (upper n - err n) := by
  have hi : stop n (index n) := Nat.find_spec (stops n)
  have hj : index n ≤ n+1 := Nat.find_min' (stops n) (show stop n (n+1) from Or.inl (by omega))
  have hk : 0 < index n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hi
    have h0 := passes hn le_rfl zero_bohr
    simp [stop,h0] at hi
  have hp := Nat.find_min (stops n) (show index n - 1 < index n by omega)
  have he : upper n - err n = ((index n - 1 : ℕ):ℝ) / n := by
    unfold upper err
    rw [Nat.cast_sub hk, Nat.cast_one, sub_div]
  rw [he]
  refine ⟨by positivity,(div_le_one (by positivity)).2 ?_,?_⟩
  · exact_mod_cast (show index n - 1 ≤ n by omega)
  exact of_not_not fun h => hp (Or.inr h)

lemma upper_strict {n : ℕ} (hn : 0 < n) : radius < upper n := by
  by_contra! h
  have h0 : 0 ≤ upper n := by unfold upper; positivity
  have hh : Bohr (upper n) := (bohr_iff h0).2 fun a ha s =>
    (mass_mono h0 h s a).trans ((bohr_iff exact_radius.2.1.le).1 exact_radius.2.2.1 a ha s)
  rcases (show stop n (index n) from Nat.find_spec (stops n)) with h'|h'
  · have : 1 < upper n := (one_lt_div (by positivity : (0:ℝ) < n)).2 (by exact_mod_cast h')
    exact this.not_ge (bohr_le_one h0 hh)
  exact h' (passes hn h0 hh)

theorem bracket {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    Bohr (lower n t) ∧ lower n t ≤ radius ∧ radius < upper n := by
  obtain ⟨h1,h2,h3⟩ := adjacent hn
  have h : Bohr (lower n t) := certified_lower hn h1 h2 h3 ht ht'
  have hp : 0 < loss n t := zero_lt_one.trans_le (loss_ge n ht ht')
  exact ⟨h, (root_greatest exact_radius.1).2
    ⟨div_nonneg (mul_nonneg ht h1) hp.le,to_hol h⟩, upper_strict hn⟩

theorem upper_limit : Tendsto upper atTop (𝓝 radius) := by
  apply tendsto_order.mpr
  refine ⟨fun _ h => (eventually_gt_atTop 0).mono fun n hn => h.trans (upper_strict hn),?_⟩
  intro c hc
  have hp := exact_radius.2.1
  obtain ⟨t,ht,h1⟩ := exists_between ((div_lt_one (hp.trans hc)).mpr hc)
  have ht0 : 0 < t := (div_pos hp (hp.trans hc)).trans ht
  have hl : Tendsto (fun n => radius * loss n t / t + err n) atTop (𝓝 (radius / t)) := by
    simpa using (((loss_vanish ht0.le h1).const_mul radius).div_const t).add err_vanish
  have hc' : radius / t < c := (div_lt_iff₀ ht0).2 (by
    rw [mul_comm]; exact (div_lt_iff₀ (hp.trans hc)).mp ht)
  filter_upwards [eventually_gt_atTop 0,hl.eventually (gt_mem_nhds hc')] with n hn h
  have hl' := (bracket hn ht0.le h1).2.1
  have hd := (div_le_iff₀ (zero_lt_one.trans_le (loss_ge n ht0.le h1))).mp hl'
  apply lt_of_le_of_lt _ h
  rw [← sub_le_iff_le_add, le_div_iff₀ ht0, mul_comm]
  exact hd

theorem upper_witness :
    ∀ᶠ n in atTop, ¬ Test n (upper n) ∧
    ∃ a, supported (box n) a ∧ Schur a ∧ 1 < mass (box n) a (upper n) := by
  filter_upwards [eventually_gt_atTop 0,upper_limit.eventually (gt_mem_nhds exact_radius.1.2.1)]
    with n hn hu
  have hi : ¬ Test n (upper n) := by
    rcases (show stop n (index n) from Nat.find_spec (stops n)) with h|h
    · exact False.elim (hu.not_ge (one_le_div (by positivity : (0:ℝ) < n) |>.2
        (by exact_mod_cast h.le)))
    exact h
  exact ⟨hi, fail_witness hn (by unfold upper; positivity) hi⟩

end Tridisc
