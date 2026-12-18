module
public import TridiscBohr.Envelope
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Tridisc

def samples (n : ℕ) (b : Coeff) : Set ℝ :=
  insert 1 ((fun z => (poly (box n) b z).re) '' {z | nodes n z})
def peak (n : ℕ) (b : Coeff) := sSup (samples n b)
def ratio (n : ℕ) (r : ℝ) (b : Coeff) := score n b r / (peak n b + err n)
def tables (n : ℕ) : Set Coeff :=
  {b | b 0 = 0 ∧ ∀ i ∈ box n, lattice n (b i) ∧ ‖b i‖ ≤ 2}
def entries (n : ℕ) (r : ℝ) : Set ℝ := insert 0 (ratio n r '' tables n)
def panel (n : ℕ) (r : ℝ) := sSup (entries n r)
def Equation (r : ℝ) := 0 ≤ r ∧ r < 1 ∧ Tendsto (fun n => panel n r) atTop (𝓝 1)

private lemma lattice_finite {n : ℕ} (hn : 0 < n) :
    {z : ℂ | lattice n z ∧ ‖z‖ ≤ 2}.Finite := by
  let u : ℤ := 24 * (n:ℤ)^5
  let v := Set.finite_Icc (-u) u
  have hm := mesh_pos hn
  have hu : (u:ℝ) = 2 * mesh n := by simp [u,mesh]; ring
  have in_range (k : ℤ) (h : |(k:ℝ)/mesh n| ≤ 2) : k ∈ Set.Icc (-u) u := by
    rw [abs_div,abs_of_pos hm,div_le_iff₀ hm,← hu] at h
    exact abs_le.mp (by exact_mod_cast h : |k| ≤ u)
  apply ((v.prod v).image (fun p : ℤ × ℤ => (⟨p.1/mesh n,p.2/mesh n⟩ : ℂ))).subset
  rintro z ⟨⟨⟨k,hk⟩,⟨l,hl⟩⟩,hz⟩
  refine ⟨(k,l), ⟨in_range k ?_, in_range l ?_⟩, Complex.ext hk.symm hl.symm⟩
  · rw [← hk]; exact (Complex.abs_re_le_norm _).trans hz
  rw [← hl]; exact (Complex.abs_im_le_norm _).trans hz

theorem samples_finite {n : ℕ} (hn : 0 < n) (b : Coeff) : (samples n b).Finite := by
  have v := lattice_finite hn
  have h : {z | nodes n z}.Finite := by
    apply (v.prod (v.prod v)).subset
    rintro z ⟨⟨h1,h2,h3⟩,g1,g2,g3⟩
    exact ⟨⟨g1,by linarith⟩,⟨g2,by linarith⟩,⟨g3,by linarith⟩⟩
  exact (h.image _).insert _

theorem entries_finite {n : ℕ} (hn : 0 < n) (r : ℝ) : (entries n r).Finite := by
  let A := {z : ℂ | lattice n z ∧ ‖z‖ ≤ 2}
  let extB (x : ↥(box n) → ℂ) : Coeff := fun i => if h : i ∈ box n then x ⟨i,h⟩ else 0
  have h : {x : ↥(box n) → ℂ | ∀ i, x i ∈ A}.Finite :=
    Set.Finite.pi' (t := fun _ : ↥(box n) => A) fun _ => lattice_finite hn
  apply Set.Finite.insert
  apply (h.image (fun x => ratio n r (extB x))).subset
  rintro _ ⟨b,hb,rfl⟩
  let x : ↥(box n) → ℂ := fun i => b i
  refine ⟨x, fun i => hb.2 i i.property, ?_⟩
  have hp : poly (box n) (extB x) = poly (box n) b := by
    ext1 z
    apply sum_congr rfl
    intro i hi
    simp [extB,x,hi]
  have hs : score n (extB x) r = score n b r := by
    apply sum_congr rfl
    intro i hi
    simp [extB,x,hi]
  simp only [ratio, peak, samples, hp, hs]

lemma peak_spec {n : ℕ} (hn : 0 < n) (b : Coeff) :
    1 ≤ peak n b ∧ ∀ z, nodes n z → (poly (box n) b z).re ≤ peak n b := by
  have hb := (samples_finite hn b).bddAbove
  exact ⟨le_csSup hb (Set.mem_insert _ _),
    fun z hz => le_csSup hb (Set.mem_insert_of_mem _ ⟨z,hz,rfl⟩)⟩

lemma peak_le {n : ℕ} {b : Coeff} {d : ℝ} (hd : 1 ≤ d)
    (h : ∀ z, nodes n z → (poly (box n) b z).re ≤ d) : peak n b ≤ d := by
  apply csSup_le ⟨1, Set.mem_insert _ _⟩
  rintro y (rfl|⟨z,hz,rfl⟩)
  · exact hd
  exact h z hz

lemma denom_pos {n : ℕ} (hn : 0 < n) (b : Coeff) : 0 < peak n b + err n :=
  add_pos_of_pos_of_nonneg (zero_lt_one.trans_le (peak_spec hn b).1) (by unfold err; positivity)

lemma panel_nn {n : ℕ} (hn : 0 < n) (r : ℝ) : 0 ≤ panel n r :=
  le_csSup (entries_finite hn r).bddAbove (Set.mem_insert _ _)

lemma score_panel {n : ℕ} (hn : 0 < n) (r : ℝ) {b : Coeff} (hb : b ∈ tables n) :
    score n b r ≤ panel n r * (peak n b + err n) :=
  (div_le_iff₀ (denom_pos hn b)).mp (le_csSup (entries_finite hn r).bddAbove
    (Set.mem_insert_of_mem _ ⟨b,hb,rfl⟩))

lemma panel_le {n : ℕ} (hn : 0 < n) {r c : ℝ} (hc : 0 ≤ c)
    (h : ∀ b ∈ tables n, score n b r ≤ c * (peak n b + err n)) : panel n r ≤ c := by
  apply csSup_le ⟨0,Set.mem_insert _ _⟩
  rintro y (rfl|⟨b,hb,rfl⟩)
  · exact hc
  exact (div_le_iff₀ (denom_pos hn b)).2 (h b hb)

theorem test_iff {n : ℕ} (hn : 0 < n) (r : ℝ) : Test n r ↔ panel n r ≤ 1 := by
  constructor
  · intro h
    apply panel_le hn zero_le_one
    intro b hb
    rw [one_mul]
    exact h b hb.1 hb.2 _ (peak_spec hn b).1 (peak_spec hn b).2
  intro h b h0 hb D hd hz
  exact (score_panel hn r (b := b) ⟨h0,hb⟩).trans
    ((mul_le_of_le_one_left (denom_pos hn b).le h).trans (add_le_add_left (peak_le hd hz) _))

lemma panel_upper {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    panel n r ≤ envelope r := by
  apply panel_le hn (env_nn hr hr')
  intro b hb
  let d := peak n b + err n
  have hd : 0 < d := denom_pos hn b
  let a : Coeff := fun i => if i ∈ box n then (d:ℂ)⁻¹ * b i else 0
  have hs : supported (box n) a := by intro i hi; simp [a,hi]
  have ha : Pos a := by
    refine ⟨by simp [a,hb.1],(polynomial hs).1,fun z hz => ?_⟩
    have H : val a z = (d:ℂ)⁻¹ * poly (box n) b z := by
      rw [(polynomial hs).2]
      unfold poly
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      simp [a,hi,mul_assoc]
    rw [H, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, inv_mul_le_iff₀ hd, mul_one]
    exact grid_bound hn hb.2 (peak_spec hn b).2 z hz
  refine (score_le hn b hr).trans ?_
  apply (div_le_iff₀ hd).mp
  refine le_trans (le_of_eq ?_) (mass_le hr hr' ha (box n))
  unfold mass
  rw [sum_div]
  apply sum_congr rfl
  intro i hi
  simp [a,hi,abs_of_pos hd,div_eq_mul_inv]
  ring

theorem panel_error {n : ℕ} (hn : 0 < n) {r t : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (ht : 0 ≤ t) (ht' : t < 1) :
    envelope r ≤ panel n r * (1 + tail n t + 2 * err n) + tail n t + err n +
      (major r - major (t*r)) := by
  have he : 0 ≤ err n := by unfold err; positivity
  have hf := tail_nonneg n ht ht'
  refine (env_mod (mul_nonneg ht hr) (mul_le_of_le_one_left hr ht'.le) hr').trans
    (add_le_add_left (env_le ?_) _)
  intro a ha s
  let b := fun i => snap n (dil t a i)
  have hb : b ∈ tables n := ⟨by simp [b,dil,ha.1],snapped hn ha ht ht'⟩
  have hd : peak n b ≤ 1 + tail n t + err n :=
    peak_le (by linarith) (fun _ hz => evaluation ha hn ht ht' hz.1)
  have hx := (score_panel hn r hb).trans (mul_le_mul_of_nonneg_left
    (show peak n b + err n ≤ 1 + tail n t + 2 * err n by linarith) (panel_nn hn r))
  exact (rounded_mass hn hr hr'.le ht ht' ha s).trans (add_le_add_left (add_le_add_left hx _) _)

theorem panel_limit {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Tendsto (fun n => panel n r) atTop (𝓝 (envelope r)) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    have hlim : Tendsto (fun t : ℝ => c + (major r - major (t*r))) (𝓝[<] 1) (𝓝 c) := by
      have hm : Tendsto (fun t : ℝ => major (t*r)) (𝓝[<] 1) (𝓝 (major r)) :=
        (major_cts hr').tendsto.comp (by simpa using
          (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio 1) (tendsto_id (α := ℝ) (x := 𝓝 1))).mul_const r)
      simpa using ((tendsto_const_nhds (x := major r)).sub hm).const_add c
    obtain ⟨t,hc',ht,ht'⟩ := ((hlim.eventually (gt_mem_nhds hc)).and
      (Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num))).exists
    have he := tail_vanish ht.le ht'
    have hj : Tendsto (fun n => c * (1 + tail n t + 2 * err n) + tail n t + err n +
        (major r - major (t*r))) atTop (𝓝 (c + (major r - major (t*r)))) := by
      simpa using (((((he.const_add 1).add (err_vanish.const_mul 2)).const_mul c).add
        he).add err_vanish).add_const (major r - major (t*r))
    filter_upwards [eventually_gt_atTop 0, hj.eventually (gt_mem_nhds hc')] with n hn h
    by_contra! hle
    have hnon : 0 ≤ 1 + tail n t + 2 * err n := by
      have := tail_nonneg n ht.le ht'
      unfold err; positivity
    exact h.not_ge ((panel_error hn hr hr' ht.le ht').trans
      (add_le_add_left (add_le_add_left (add_le_add_left
        (mul_le_mul_of_nonneg_right hle hnon) _) _) _))
  intro c hc
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (panel_upper hn hr hr').trans_lt hc

end Tridisc
