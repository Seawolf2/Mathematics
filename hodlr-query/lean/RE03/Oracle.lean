module
public import RE03.Geometry
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section
namespace RE03
open MeasureTheory Matrix ProbabilityTheory
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Hist (n q : ℕ) := Fin q → Vec n

variable {n q k h : ℕ} {Ω : Type} [MeasurableSpace Ω]

def answer (A : Mat n) (request : Bool × Vec n) : Vec n :=
  if request.1 then Aᵀ *ᵥ request.2 else A *ᵥ request.2

theorem measurable_answer (A : Mat n) : Measurable (answer A) := by
  have prod (B : Mat n) : Measurable (fun r : Bool × Vec n => B *ᵥ r.2) := by
    refine Measurable.of_eval fun i => ?_
    simp only [mulVec, dotProduct]
    fun_prop
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) (prod _) (prod _)

/-- Slots contain earlier answers. Unfilled slots are zero. The entire random seed
is available to each measurable choice of direction and side. -/
structure Strategy (n q : ℕ) (Ω : Type) [MeasurableSpace Ω] where
  ask : Fin q → Ω × Hist n q → Bool × Vec n
  finish : Ω × Hist n q → Mat n
  asks : ∀ i, Measurable (ask i)
  finishes : Measurable finish

namespace Strategy
variable (s : Strategy n q Ω) (A : Mat n)
def history : ℕ → Ω → Hist n q
  | 0 => fun _ _ => 0
  | i+1 => fun ω j =>
      if j.val = i then answer A (s.ask j (ω, history i ω)) else history i ω j

def run (ω : Ω) := s.finish (ω, s.history A q ω)
def Nonadaptive : Prop := ∀ i ω x y, s.ask i (ω,x) = s.ask i (ω,y)

theorem measurable_history (i : ℕ) : Measurable (s.history A i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    refine Measurable.of_eval fun j => ?_
    by_cases hj : j.val = i
    · simp only [history, hj, ↓reduceIte]
      exact (measurable_answer A).comp ((s.asks j).comp (measurable_id.prodMk ih))
    · simp only [history, hj, ↓reduceIte]
      exact ih.eval

theorem measurable_run : Measurable (s.run A) :=
  s.finishes.comp (measurable_id.prodMk (s.measurable_history A q))

end Strategy

def gaussianSketch (n p : ℕ) : Measure (Fin p → Vec n) :=
  Measure.pi (fun _ => Measure.pi (fun _ => gaussianReal 0 1))

theorem gaussian_probability (n p : ℕ) : IsProbabilityMeasure (gaussianSketch n p) := by
  unfold gaussianSketch
  infer_instance

def success (k h : ℕ) (ε : ℝ) (A : Mat (size k h)) (B : Ω → Mat (size k h)) :=
  {ω | loss A (B ω) ≤ (1+ε)^2 * optSq k h A}

theorem measurable_success (ε : ℝ) (A : Mat (size k h)) {B : Ω → Mat (size k h)}
    (hb : Measurable B) : MeasurableSet (success k h ε A B) := by
  apply measurableSet_le _ measurable_const
  unfold loss
  fun_prop

/-- Fixed input guarantee. Properness holds for every output, including on failure. -/
def Achieves (k h : ℕ) (ε : ℝ) (μ : Measure Ω) (s : Strategy (size k h) q Ω) :=
  ∀ A, (∀ ω, Proper k h (s.run A ω)) ∧
    99/100 ≤ μ.real (success k h ε A (s.run A))

def Feasible (k h : ℕ) (ε : ℝ) (q : ℕ) :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
    ∃ s : Strategy (size k h) q Ω, Achieves k h ε μ s

def qStar (k h : ℕ) (ε : ℝ) := sInf {q | Feasible k h ε q}

theorem expected_excess {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℝ} (he : 0 < ε)
    (A : Mat (size k h)) {B : Ω → Mat (size k h)} (hb : Measurable B)
    (hp : ∀ ω, Proper k h (B ω))
    (hi : Integrable (fun ω => loss A (B ω) - optSq k h A) μ)
    (hm : (∫ ω, loss A (B ω) - optSq k h A ∂μ) ≤ ε * optSq k h A / 50) :
    99/100 ≤ μ.real (success k h ε A B) ∧
    (Proper k h A → ∀ᵐ ω ∂μ, A = B ω) := by
  let Z := fun ω => loss A (B ω) - optSq k h A
  have hn : 0 ≤ᵐ[μ] Z :=
    Filter.Eventually.of_forall fun ω => sub_nonneg.mpr (proper_loss (hp ω))
  have hs := measurable_success ε A hb
  have hadd := measureReal_add_measureReal_compl (μ := μ) hs
  rw [probReal_univ] at hadd
  rcases (opt_nonneg k h A).eq_or_lt with ho|ho
  · have hzero : (∫ ω, Z ω ∂μ) = 0 := by
      exact le_antisymm (hm.trans (by rw [←ho]; simp)) (integral_nonneg_of_ae hn)
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hzero
    have eq : ∀ᵐ ω ∂μ, A = B ω := by
      filter_upwards [hz] with ω hw
      change loss A (B ω) - optSq k h A = 0 at hw
      exact loss_zero.mp (by linarith)
    have ht : μ (success k h ε A B)ᶜ = 0 := by
      apply ae_iff.mp
      filter_upwards [eq] with ω hw
      change loss A (B ω) ≤ _
      rw [loss_zero.mpr hw, ←ho, mul_zero]
    have ht' : μ.real (success k h ε A B)ᶜ = 0 := by simp [Measure.real, ht]
    exact ⟨by linarith, fun _ => eq⟩
  · have pos : 0 < 2 * ε * optSq k h A := by positivity
    have mark := mul_meas_ge_le_integral_of_nonneg hn hi (2 * ε * optSq k h A)
    have bound : μ.real {ω | 2 * ε * optSq k h A ≤ Z ω} ≤ 1 / 100 := by
      apply le_of_mul_le_mul_left _ pos
      exact mark.trans (hm.trans (by linarith))
    have bad : μ.real (success k h ε A B)ᶜ ≤ 1 / 100 := by
      refine (measureReal_mono ?_).trans bound
      intro ω hw
      change ¬ loss A (B ω) ≤ (1+ε)^2 * optSq k h A at hw
      change 2 * ε * optSq k h A ≤ loss A (B ω) - optSq k h A
      nlinarith [mul_nonneg (sq_nonneg ε) ho.le]
    exact ⟨by linarith, fun ha => False.elim (ho.ne (exact_input ha).symm)⟩

def readColumns (n : ℕ) : Strategy n n Unit where
  ask i _ := (false, Pi.single i 1)
  finish p := Matrix.of fun i j => p.2 j i
  asks _ := measurable_const
  finishes := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.of_apply]
    fun_prop

theorem read_correct (A : Mat n) : (readColumns n).run A () = A := by
  have e (i : ℕ) (j : Fin n) (hj : j.val < i) :
      (readColumns n).history A i () j = A.col j := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases hji : j.val = i
      · simp [Strategy.history,hji,answer,readColumns]
      · simp only [Strategy.history, hji, ↓reduceIte]
        exact ih (by omega)
  ext i j
  exact congrFun (e n j j.isLt) i

end RE03
