module
public import TridiscBohr.Reduction
@[expose] public section
noncomputable section
open Finset
namespace Tridisc

def box (n : ℕ) := range n ×ˢ (range n ×ˢ range n)
def mesh (n : ℕ) : ℝ := 12 * (n:ℝ)^5
def err (n : ℕ) : ℝ := 1 / n
def lattice (n : ℕ) (w : ℂ) :=
  (∃ k : ℤ, w.re = k / mesh n) ∧ (∃ k : ℤ, w.im = k / mesh n)
def nodes (n : ℕ) (z : Point) := closed z ∧
  lattice n z.1 ∧ lattice n z.2.1 ∧ lattice n z.2.2
def down (n : ℕ) (u : ℝ) := (⌊u * mesh n⌋ : ℝ) / mesh n
def score (n : ℕ) (a : Coeff) (r : ℝ) :=
  ∑ i ∈ box n, down n ‖a i‖ * r ^ deg i

/-- Only the restriction of b to the box is used. D can be taken to be
the largest of 1 and the finitely many node evaluations. -/
def Test (n : ℕ) (r : ℝ) :=
  ∀ b : Coeff, b 0 = 0 → (∀ i ∈ box n, lattice n (b i) ∧ ‖b i‖ ≤ 2) →
    ∀ D : ℝ, 1 ≤ D → (∀ z, nodes n z → (poly (box n) b z).re ≤ D) →
      score n b r ≤ D + err n

lemma box_zero {n : ℕ} (hn : 0 < n) : (0:Idx) ∈ box n := by simp [box, hn]
lemma card_box (n : ℕ) : (box n).card = n^3 := by simp [box]; ring
lemma deg_box {n : ℕ} {i : Idx} (hi : i ∈ box n) : deg i ≤ 3*n := by
  simp [box] at hi; unfold deg; omega
lemma mesh_pos {n : ℕ} (hn : 0 < n) : 0 < mesh n := by unfold mesh; positivity

lemma cost {n : ℕ} (hn : 0 < n) {f : Idx → ℝ}
    (h : ∀ i ∈ box n, f i ≤ 12 * n / mesh n) : ∑ i ∈ box n, f i ≤ err n := by
  refine (sum_le_sum h).trans ?_
  rw [sum_const, card_box, nsmul_eq_mul]
  unfold mesh err
  push_cast
  exact le_of_eq (by field_simp)

lemma down_spec {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ down n u ∧ down n u ≤ u ∧ u ≤ down n u + 1 / mesh n := by
  have hm := mesh_pos hn
  unfold down
  refine ⟨div_nonneg (by exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg hu hm.le)) hm.le, (div_le_iff₀ hm).2 (Int.floor_le _), ?_⟩
  rw [← add_div, le_div_iff₀ hm]
  exact (Int.lt_floor_add_one _).le

def trunc (n : ℕ) (u : ℝ) := if 0 ≤ u then down n u else -down n (-u)
private lemma trunc_spec {n : ℕ} (hn : 0 < n) (u : ℝ) :
    (∃ k : ℤ, trunc n u = k / mesh n) ∧ |trunc n u| ≤ |u| ∧
    |u - trunc n u| ≤ 1 / mesh n := by
  unfold trunc
  split_ifs with h
  · obtain ⟨h1,h2,h3⟩ := down_spec hn h
    refine ⟨⟨_, rfl⟩, by rwa [abs_of_nonneg h, abs_of_nonneg h1], ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h2)]; linarith
  obtain ⟨h1,h2,h3⟩ := down_spec hn (show 0 ≤ -u by linarith)
  refine ⟨⟨-⌊-u * mesh n⌋, by simp [down, neg_div]⟩, ?_, ?_⟩
  · rwa [abs_neg, abs_of_nonneg h1, abs_of_neg (not_le.mp h)]
  rw [abs_of_nonpos (by linarith : u - -down n (-u) ≤ 0)]
  linarith

def snap (n : ℕ) (z : ℂ) : ℂ := ⟨trunc n z.re, trunc n z.im⟩
@[simp] lemma snap_zero (n : ℕ) : snap n 0 = 0 := by
  apply Complex.ext <;> simp [snap, trunc, down]
lemma snap_spec {n : ℕ} (hn : 0 < n) (z : ℂ) :
    lattice n (snap n z) ∧ ‖snap n z‖ ≤ ‖z‖ ∧ ‖z - snap n z‖ ≤ 2 / mesh n := by
  obtain ⟨hr, hr', hr''⟩ := trunc_spec hn z.re
  obtain ⟨hi, hi', hi''⟩ := trunc_spec hn z.im
  refine ⟨⟨hr,hi⟩, ?_, (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simpa only [snap, ← sq, sq_abs] using add_le_add
      (pow_le_pow_left₀ (abs_nonneg _) hr' 2) (pow_le_pow_left₀ (abs_nonneg _) hi' 2)
  · simp only [Complex.sub_re, Complex.sub_im, snap]
    exact (add_le_add hr'' hi'').trans_eq (by ring)

private lemma prod_dist {a b c d : ℂ} (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖a*c - b*d‖ ≤ ‖a-b‖ + ‖c-d‖ := by
  rw [show a*c - b*d = (a-b)*d + a*(c-d) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hd)
    (mul_le_of_le_one_left (norm_nonneg _) ha)

private lemma pow_dist {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : ‖z‖ ≤ 1) (k : ℕ) :
    ‖z^k - (snap n z)^k‖ ≤ k * (2 / mesh n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (prod_dist (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz)
      ((snap_spec hn z).2.1.trans hz)).trans (add_le_add ih (snap_spec hn z).2.2)

private def near (n : ℕ) (z : Point) : Point := (snap n z.1, snap n z.2.1, snap n z.2.2)
private lemma mon_dist {n : ℕ} (hn : 0 < n) {z : Point} (hz : closed z) (i : Idx) :
    ‖mon z i - mon (near n z) i‖ ≤ deg i * (2 / mesh n) := by
  have H {w : ℂ} (h : ‖w‖ ≤ 1) (k : ℕ) : ‖snap n w ^ k‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ((snap_spec hn w).2.1.trans h)
  have hj : ‖z.1 ^ i.1‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz.1
  have hk : ‖z.2.1 ^ i.2.1‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz.2.1
  have hl : ‖z.1 ^ i.1 * z.2.1 ^ i.2.1‖ ≤ 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hk).trans hj
  simp only [mon, near, deg, Nat.cast_add, add_mul]
  exact (prod_dist hl (H hz.2.2 _)).trans (add_le_add
    ((prod_dist hj (H hz.2.1 _)).trans (add_le_add (pow_dist hn hz.1 _) (pow_dist hn hz.2.1 _)))
    (pow_dist hn hz.2.2 _))

lemma grid_bound {n : ℕ} (hn : 0 < n) {b : Coeff}
    (hb : ∀ i ∈ box n, lattice n (b i) ∧ ‖b i‖ ≤ 2)
    {D : ℝ} (hd : ∀ z, nodes n z → (poly (box n) b z).re ≤ D) :
    ∀ z, disc z → (poly (box n) b z).re ≤ D + err n := by
  intro z hz
  have hc : closed z := ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  have hg : nodes n (near n z) := ⟨⟨(snap_spec hn _).2.1.trans hc.1,
    (snap_spec hn _).2.1.trans hc.2.1,(snap_spec hn _).2.1.trans hc.2.2⟩,
    (snap_spec hn _).1,(snap_spec hn _).1,(snap_spec hn _).1⟩
  have hh : ‖poly (box n) b z - poly (box n) b (near n z)‖ ≤ err n := by
    unfold poly
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (cost hn fun i hi => ?_)
    rw [← mul_sub, norm_mul]
    have hm := mesh_pos hn
    have hdeg : (deg i : ℝ) ≤ 3 * n := by exact_mod_cast deg_box hi
    refine (mul_le_mul (hb i hi).2 (mon_dist hn hc i) (norm_nonneg _) (by norm_num)).trans ?_
    have hx := mul_le_mul_of_nonneg_right hdeg (show 0 ≤ 2 / mesh n by positivity)
    exact (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  have hh' := (Complex.re_le_norm _).trans hh
  rw [Complex.sub_re] at hh'
  linarith [hd _ hg]

lemma score_le {n : ℕ} (hn : 0 < n) (b : Coeff) {r : ℝ} (hr : 0 ≤ r) :
    score n b r ≤ mass (box n) b r :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right
    (down_spec hn (norm_nonneg _)).2.1 (by positivity)

def counterexample (n : ℕ) (b : Coeff) (D r : ℝ) : Coeff :=
  let c := (D + err n + score n b r) / 2
  tangentPoly (box n) b (D + err n) c (c + 2 * n^3)

theorem counterexample_spec {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r)
    {b : Coeff} (hb : b 0 = 0) (hg : ∀ i ∈ box n, lattice n (b i) ∧ ‖b i‖ ≤ 2)
    {D : ℝ} (hD : 1 ≤ D) (hp : ∀ z, nodes n z → (poly (box n) b z).re ≤ D)
    (h : D + err n < score n b r) :
    let a := counterexample n b D r
    supported (box n) a ∧ Schur a ∧ 1 < mass (box n) a r := by
  unfold counterexample
  dsimp only
  apply witness (box_zero hn) hb (by unfold err; positivity) (grid_bound hn hg hp)
  · linarith
  · linarith [score_le hn b hr]
  have he := sum_le_sum (s := box n) (fun i hi => (hg i hi).2)
  rw [sum_const,card_box,nsmul_eq_mul,Nat.cast_pow,mul_comm] at he
  exact add_le_add_right he _

theorem fail_witness {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) (h : ¬ Test n r) :
    ∃ a, supported (box n) a ∧ Schur a ∧ 1 < mass (box n) a r := by
  unfold Test at h
  push Not at h
  obtain ⟨b,hb,hg,D,hD,hp,h⟩ := h
  exact ⟨_,counterexample_spec hn hr hb hg hD hp h⟩

theorem passes {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) (h : Bohr r) : Test n r := by
  by_contra hf
  obtain ⟨a,_,ha,hm⟩ := fail_witness hn hr hf
  exact hm.not_ge ((bohr_iff hr).1 h a ha _)

end Tridisc
