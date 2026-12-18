module
public import TridiscBohr.Grid
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Tridisc

def tail (n : ℕ) (t : ℝ) : ℝ :=
  2 * ((1-t)⁻¹ ^ 3 - (∑ k ∈ range n, t ^ k) ^ 3)

def loss (n : ℕ) (t : ℝ) := 1 + 2 * tail n t + 3 * err n

lemma geo {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    HasSum (fun i : Idx => 2 * t ^ deg i) (2 * (1-t)⁻¹ ^ 3) := by
  have h := hasSum_geometric_of_lt_one ht ht'
  have h2 := h.mul h (h.summable.mul_of_nonneg h.summable
    (fun i => pow_nonneg ht i) (fun i => pow_nonneg ht i))
  have h3 := h.mul h2 (h.summable.mul_of_nonneg h2.summable
    (fun i => pow_nonneg ht i) (fun i => mul_nonneg (pow_nonneg ht _) (pow_nonneg ht _)))
  simpa only [deg, pow_add, pow_succ, pow_zero, one_mul, mul_assoc] using h3.mul_left 2

lemma tail_eq (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    tail n t = ∑' i : ↥((↑(box n) : Set Idx)ᶜ), 2 * t ^ deg i := by
  have h := (geo ht ht').summable.sum_add_tsum_compl (s := box n)
  rw [(geo ht ht').tsum_eq] at h
  have hf : (∑ i ∈ box n, 2 * t^deg i) = 2 * (∑ k ∈ range n, t^k)^3 := by
    simp only [box, sum_product, deg, pow_add, ← mul_sum, ← sum_mul, mul_assoc]
    ring
  rw [hf] at h
  unfold tail
  linarith

lemma tail_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) : 0 ≤ tail n t := by
  rw [tail_eq n ht ht']
  exact tsum_nonneg fun _ => by positivity

lemma tail_vanish {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    Tendsto (fun n => tail n t) atTop (𝓝 0) := by
  have h := ((hasSum_geometric_of_lt_one ht ht').tendsto_sum_nat.pow 3)
  convert ((tendsto_const_nhds (x := (1-t)⁻¹ ^ 3)).sub h).const_mul 2 using 2
  all_goals first | rfl | ring

lemma err_vanish : Tendsto err atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat

lemma loss_vanish {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    Tendsto (fun n => loss n t) atTop (𝓝 1) := by
  simpa [loss] using ((tendsto_const_nhds (x := (1:ℝ))).add
    ((tail_vanish ht ht').const_mul 2)).add (err_vanish.const_mul 3)

lemma loss_ge (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) : 1 ≤ loss n t := by
  have he : 0 ≤ err n := by unfold err; positivity
  unfold loss; linarith [tail_nonneg n ht ht']

lemma tail_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) {f : Idx → E}
    (h : ∀ i, ‖f i‖ ≤ 2 * t ^ deg i) :
    ‖(∑' i, f i) - ∑ i ∈ box n, f i‖ ≤ tail n t := by
  have hs := (geo ht ht').summable.of_norm_bounded h
  rw [← hs.sum_add_tsum_compl (s := box n), add_sub_cancel_left, tail_eq n ht ht']
  have hu := (hs.subtype (fun i => i ∉ box n)).norm
  exact (norm_tsum_le_tsum_norm hu).trans
    (hu.tsum_le_tsum (fun i => h i) ((geo ht ht').summable.subtype _))

def dil (t : ℝ) (a : Coeff) : Coeff := fun i => a i * mon (diag t) i
lemma dil_norm {t : ℝ} (ht : 0 ≤ t) (a : Coeff) (i : Idx) :
    ‖dil t a i‖ = ‖a i‖ * t ^ deg i := by
  simp only [dil, mon_diag, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ht _)]

lemma small_round {n : ℕ} (hn : 0 < n) : 2 / mesh n ≤ 12 * n / mesh n ∧
    3 / mesh n ≤ 12 * n / mesh n := by
  have hm := mesh_pos hn
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  constructor <;> apply div_le_div_of_nonneg_right _ hm.le <;> linarith

lemma evaluation {a : Coeff} (ha : Pos a) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) {z : Point} (hz : closed z) :
    (poly (box n) (fun i => snap n (dil t a i)) z).re ≤ 1 + tail n t + err n := by
  have hi : disc (diag t * z) := by
    have hh (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖(t:ℂ) * w‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
      exact (mul_le_of_le_one_right ht hw).trans_lt ht'
    exact ⟨hh _ hz.1, hh _ hz.2.1, hh _ hz.2.2⟩
  have hv := ha.2.2 _ hi
  have hv' : val a (diag t * z) = val (dil t a) z := by
    simp only [val, dil, mon_mul, mul_assoc]
  rw [hv'] at hv
  have he : ‖val (dil t a) z - poly (box n) (dil t a) z‖ ≤ tail n t := by
    apply tail_bound n ht ht'
    intro i
    rw [norm_mul, dil_norm ht]
    exact (mul_le_of_le_one_right (by positivity) (mon_norm hz _)).trans
      (mul_le_mul_of_nonneg_right (ha.coeff _) (by positivity))
  have hg : ‖poly (box n) (fun i => snap n (dil t a i)) z - poly (box n) (dil t a) z‖ ≤ err n := by
    unfold poly
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (cost hn fun i _ => ?_)
    rw [← sub_mul, norm_mul, norm_sub_rev]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mon_norm hz _)).trans
      ((snap_spec hn _).2.2.trans (small_round hn).1)
  rw [norm_sub_rev] at he
  have h1 := (Complex.re_le_norm _).trans he
  have h2 := (Complex.re_le_norm _).trans hg
  rw [Complex.sub_re] at h1 h2
  linarith

lemma score_error {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (b : Coeff) :
    mass (box n) b r ≤ score n (fun i => snap n (b i)) r + err n := by
  rw [← sub_le_iff_le_add']
  unfold mass score
  rw [← sum_sub_distrib]
  apply cost hn
  intro i _
  rw [← sub_mul]
  have h : ‖b i‖ - down n ‖snap n (b i)‖ ≤ 3 / mesh n := by
    have h1 := (norm_sub_norm_le (b i) (snap n (b i))).trans (snap_spec hn _).2.2
    have h2 := (down_spec hn (norm_nonneg (snap n (b i)))).2.2
    rw [show 3 / mesh n = 2 / mesh n + 1 / mesh n by ring]
    linarith
  have hm := mesh_pos hn
  exact (mul_le_mul h (pow_le_one₀ hr hr') (by positivity)
    (by positivity)).trans (by simpa using (small_round hn).2)

theorem rounded_mass {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) {a : Coeff} (ha : Pos a)
    (s : Finset Idx) : mass s a (t*r) ≤
      score n (fun i => snap n (dil t a i)) r + tail n t + err n := by
  let b := dil t a
  have hm : mass (box n) a (t*r) = mass (box n) b r := by
    simp only [mass, b, dil_norm ht, mul_pow, mul_assoc]
  have hd : ‖absSum a (t*r) - mass (box n) a (t*r)‖ ≤ tail n t := by
    apply tail_bound n ht ht'
    intro i
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (ha.coeff _) (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right ht hr') _) (by positivity) (by norm_num)
  have hs : mass s a (t*r) ≤ absSum a (t*r) :=
    (ha.2.1.mass (mul_nonneg ht hr) ((mul_le_of_le_one_right ht hr').trans_lt ht')).sum_le_tsum
      s (fun _ _ => by positivity)
  rw [Real.norm_eq_abs, abs_le] at hd
  change _ ≤ score n (fun i => snap n (b i)) r + tail n t + err n
  linarith [score_error hn hr hr' b]

lemma snapped {n : ℕ} (hn : 0 < n) {a : Coeff} (ha : Pos a) {t : ℝ} (ht : 0 ≤ t)
    (ht' : t < 1) (i : Idx) (_ : i ∈ box n) :
    lattice n (snap n (dil t a i)) ∧ ‖snap n (dil t a i)‖ ≤ 2 := by
  refine ⟨(snap_spec hn _).1, (snap_spec hn _).2.1.trans ?_⟩
  rw [dil_norm ht]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht ht'.le)).trans (ha.coeff i)

theorem universal_mass {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : Test n r) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) {a : Coeff} (ha : Pos a)
    (s : Finset Idx) : mass s a (t*r) ≤ loss n t := by
  have he : 0 ≤ err n := by unfold err; positivity
  have hf := tail_nonneg n ht ht'
  have hc := h (fun i => snap n (dil t a i)) (by simp [dil,ha.1]) (snapped hn ha ht ht')
    (1 + tail n t + err n) (by linarith) (fun _ hz => evaluation ha hn ht ht' hz.1)
  unfold loss
  linarith [rounded_mass hn hr hr' ht ht' ha s]

theorem certified_lower {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : Test n r) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    Bohr (t*r / loss n t) := by
  have hl := loss_ge n ht ht'
  have hp : 0 < loss n t := by linarith
  apply pos_to_bohr (by positivity)
  intro a ha s
  refine le_trans (b := mass s a (t*r) / loss n t) ?_
    ((div_le_iff₀ hp).2 (by rw [one_mul]; exact universal_mass hn hr hr' h ht ht' ha s))
  unfold mass
  rw [sum_div]
  apply sum_le_sum
  intro i _
  by_cases hi : i = 0
  · simp [hi, ha.1]
  rw [div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) hp (le_self_pow₀ hl (deg_pos hi).ne')

end Tridisc
