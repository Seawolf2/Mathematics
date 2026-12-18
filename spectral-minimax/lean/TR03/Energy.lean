module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace TR03
open Matrix

abbrev Sq (ι : Type) := Matrix ι ι ℝ
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Sq ι}

def energy (A : Sq ι) (x : ι → ℝ) := x ⬝ᵥ A *ᵥ x
def low (A : Sq ι) (z : ℝ) := 1 ≤ z*trace A⁻¹

theorem complete (ha : A.PosDef) (x : ι → ℝ) (i : ι) (t : ℝ) :
    0 ≤ energy A x - 2*t*x i + t^2*A⁻¹ i i := by
  let y := A⁻¹ *ᵥ (Pi.single i (1 : ℝ))
  have ay : A *ᵥ y = Pi.single i (1:ℝ) := by
    unfold y
    rw [mulVec_mulVec,mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp ha.isUnit),one_mulVec]
  have yi : y i = A⁻¹ i i := by simp [y]
  have hx : y ⬝ᵥ A *ᵥ x = x i := by
    rw [dotProduct_mulVec,← mulVec_transpose]
    have sym : Aᵀ = A := by simpa using ha.isHermitian.eq
    rw [sym,ay,single_dotProduct,one_mul]
  have p := ha.posSemidef.dotProduct_mulVec_nonneg (x - t • y)
  simp only [star_trivial,mulVec_sub,mulVec_smul,ay,sub_dotProduct,dotProduct_sub,
    smul_dotProduct,dotProduct_smul,hx,dotProduct_single,Pi.sub_apply,Pi.smul_apply,yi,smul_eq_mul] at p
  unfold energy
  linarith only [p]

theorem energy_le (ha : A.PosDef) (x : ι → ℝ) :
    x ⬝ᵥ x ≤ trace A⁻¹ * energy A x := by
  unfold dotProduct
  rw [trace,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have di : 0 < A⁻¹ i i := ha.inv.diag_pos
  have p := complete ha x i (x i / A⁻¹ i i)
  field_simp at p
  simp only [diag_apply]
  linarith only [p]

theorem compare (ha : A.PosDef) (hb : B.PosDef) {z : ℝ} (hz : 0 < z)
    (h : ∀ x, energy B x ≤ z * energy A x) :
    trace A⁻¹ ≤ z * trace B⁻¹ := by
  rw [trace,trace,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let x := A⁻¹ *ᵥ (Pi.single i (1:ℝ))
  have ax : A *ᵥ x = Pi.single i (1:ℝ) := by
    unfold x
    rw [mulVec_mulVec,mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp ha.isUnit),one_mulVec]
  have xi : x i = A⁻¹ i i := by simp [x]
  have en : energy A x = x i := by rw [energy,ax,dotProduct_single,mul_one]
  simp only [diag_apply]
  apply le_of_mul_le_mul_left _ hz
  have he := h x
  rw [en] at he
  have cp := complete hb x i z
  rw [xi] at he cp
  linarith only [cp,he]

theorem transfer (ha : A.PosDef) (hb : B.PosDef) {r z : ℝ}
    (hr : 0 ≤ r) (hz : low A z)
    (h : ∀ x, energy B x ≤ energy A x / 2 + r * (x ⬝ᵥ x)) :
    low B (z/2+r) := by
  have c : trace A⁻¹ ≤ (1/2 + r*trace A⁻¹)*trace B⁻¹ := by
    apply compare ha hb
    · have := ha.inv.posSemidef.trace_nonneg
      positivity
    intro x
    linarith only [h x, mul_le_mul_of_nonneg_left (energy_le ha x) hr]
  unfold low at *
  have tp : 0 < trace A⁻¹ := lt_of_le_of_ne ha.inv.posSemidef.trace_nonneg
    (by intro he; rw [← he,mul_zero] at hz; norm_num at hz)
  apply le_of_mul_le_mul_left _ tp
  linarith only [c,mul_le_mul_of_nonneg_right hz hb.inv.posSemidef.trace_nonneg]

theorem test_vector (hb : B.PosDef) {r : ℝ} {x : ι → ℝ}
    (p : 0 < x ⬝ᵥ x) (h : energy B x ≤ r * (x ⬝ᵥ x)) : low B r := by
  unfold low
  apply le_of_mul_le_mul_right _ p
  linarith only [energy_le hb x,mul_le_mul_of_nonneg_left h hb.inv.posSemidef.trace_nonneg]

end TR03
