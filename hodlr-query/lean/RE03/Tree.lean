module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import RE03.Bounds

/-! Threshold charges of a positive contraction on a variable-rank sibling core.
The assumptions concern scalar traces and the cap, before any probabilistic averaging. -/
@[expose] public section
noncomputable section
namespace RE03
open MassTree

def AllowedCharge (k x y w : ℝ) : Prop :=
  w = 0 ∨ ∃ a b r z : ℝ, k ≤ r ∧ 0 ≤ a ∧ 0 ≤ b ∧ a ≤ x ∧ b ≤ y ∧ a ≤ r ∧ b ≤ r ∧
    z ≤ a*b ∧ z ≤ 2*k*r ∧ r*w = z

theorem charge_le {k x y w : ℝ} (hk : 0 < k) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (c : AllowedCharge k x y w) : k*w ≤ 2*(min k x * min k y) := by
  rcases c with rfl|⟨a,b,r,z,hr,ha,hb,hax,hby,ar,br,zt,zc,rfl⟩
  · have nn := mul_nonneg (le_min hk.le hx) (le_min hk.le hy)
    linarith
  · have mono := mul_le_mul (min_le_min_left k hax) (min_le_min_left k hby)
      (le_min hk.le hb) (le_min hk.le hx)
    have e := kyFan_layer hk.le hr ha hb ar br zt zc
    apply le_of_mul_le_mul_left _ (hk.trans_le hr)
    linarith [mul_le_mul_of_nonneg_left mono (hk.le.trans hr)]

inductive SiblingSum (k : ℝ) : MassTree → ℝ → Prop where
  | leaf (x : ℝ) (h : 0 ≤ x) : SiblingSum k (.leaf x h) 0
  | fork {l r : MassTree} {a b u v : ℝ} (left : SiblingSum k l a) (right : SiblingSum k r b)
      (forward : AllowedCharge k l.mass r.mass u)
      (backward : AllowedCharge k r.mass l.mass v) :
      SiblingSum k (.fork l r) (a+b+u+v)

theorem two_sides {k w : ℝ} {t : MassTree} (hk : 0 < k) (s : SiblingSum k t w) :
    k*w ≤ 4*charge k t := by
  induction s with
  | leaf => simp [charge]
  | @fork l r a b u v _ _ hu hv ihl ihr =>
    have h₁ := charge_le hk l.mass_nonneg r.mass_nonneg hu
    have h₂ := charge_le hk r.mass_nonneg l.mass_nonneg hv
    rw [charge]
    linarith

theorem leading_trace {k w : ℝ} {t : MassTree} (hk : 0 < k) (s : SiblingSum k t w) :
    w ≤ 8*t.mass := by
  apply le_of_mul_le_mul_left _ hk
  linarith [two_sides hk s,budget hk.le t]

/-- Finite spectral thresholds suffice, since the layer functions are step functions. -/
theorem layers {ι : Type} (I : Finset ι) (dt score : ι → ℝ) (tree : ι → MassTree)
    {k : ℝ} (hk : 0 < k) (hdt : ∀ i ∈ I, 0 ≤ dt i)
    (hs : ∀ i ∈ I, SiblingSum k (tree i) (score i)) :
    ∑ i ∈ I, dt i * score i ≤ 8 * ∑ i ∈ I, dt i * (tree i).mass := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  linarith [mul_le_mul_of_nonneg_left (leading_trace hk (hs i hi)) (hdt i hi)]

/-- Scalar part of the refresh step, for the norm error a, the optimal error b,
and a bound d on the noise paired against any normalized rank-2k difference. -/
theorem truncate_patch {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (optimal : a^2 - b^2 ≤ 2*d*(a+b)) : a^2 ≤ 2*b^2 + 8*d^2 := by
  have h : a ≤ b+2*d := by
    by_contra! hh
    have := mul_pos (show 0 < a+b by linarith) (sub_pos.mpr hh)
    nlinarith
  nlinarith [sq_nonneg (b-2*d), mul_self_le_mul_self ha h]

theorem constant_pilot {left right noise x y : ℝ}
    (ho : 0 ≤ right) (h₁ : x ≤ 4*left+noise) (h₂ : y ≤ 4*right+noise+x) :
    x+y ≤ 8*(left+right)+3*noise := by
  linarith

end RE03
