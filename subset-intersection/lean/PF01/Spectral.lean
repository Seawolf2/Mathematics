module
public import PF01.Dimension

/-! Small support counts in an eigenbasis. The finite checks use kernel reduction. -/
@[expose] public section
noncomputable section
open Matrix Module Finset
open scoped MatrixOrder
namespace PF01
abbrev Four := Mat 4

def color (x : ℝ) : Fin 3 := if x < 0 then 0 else if x = 0 then 1 else 2

theorem supportCounts (c : Fin 4 → Fin 3) :
    ((∃ i, c i ≠ 1) → (upper (fun i j => c i = 1 ∧ c j = 1)).card ≤ 6) ∧
    ((∃ i, c i = 0) → (∃ i, c i = 2) →
    (upper (fun i j => c i = 1 ∧ c j = 1)).card ≤ 3 ∧
    (upper (fun i j => (c i : ℕ) + c j = 2)).card ≤ 4) := by
  have enum : ∀ a b d e : Fin 3, let f : Fin 4 → Fin 3 := ![a,b,d,e]
    ((∃ i, f i ≠ 1) → (upper (fun i j => f i = 1 ∧ f j = 1)).card ≤ 6) ∧
    ((∃ i, f i = 0) → (∃ i, f i = 2) →
    (upper (fun i j => f i = 1 ∧ f j = 1)).card ≤ 3 ∧
    (upper (fun i j => (f i : ℕ) + f j = 2)).card ≤ 4) := by
    set_option maxHeartbeats 4000000 in decide +kernel
  have e : c = ![c 0,c 1,c 2,c 3] := by funext i; fin_cases i <;> rfl
  rw [e]; exact enum _ _ _ _

def Indef (V : Four) : Prop := ¬V.PosSemidef ∧ ¬(-V).PosSemidef

theorem spectralBounds (V : Four) (h : V ∈ sym 4) (U : Submodule ℝ Four) (hu : U ≤ sym 4) :
    ((∀ X ∈ U, X * V = 0) → V ≠ 0 → finrank ℝ U ≤ 6) ∧
    (Indef V →
      ((∀ X ∈ U, X * V = 0) → finrank ℝ U ≤ 3) ∧
      ((∀ X ∈ U, X * V + V * X = 0) → finrank ℝ U ≤ 4)) := by
  have hv : V.IsHermitian := h
  let D := hv.eigenvalues
  let C := Unitary.conjStarAlgAut ℝ Four hv.eigenvectorUnitary
  let f : Four →ₗ[ℝ] Four := { toFun := C.symm, map_add' := map_add _, map_smul' := map_smul _ }
  have cf (X : Four) : f X = C.symm X := rfl
  have e : V = C (diagonal D) := by
    simpa [D,C,Function.comp_def] using hv.spectral_theorem
  have fd : C.symm V = diagonal D := C.symm_apply_eq.mpr e
  let W := U.map f
  have dim : finrank ℝ W = finrank ℝ U :=
    (Submodule.equivMapOfInjective f C.symm.injective U).finrank_eq.symm
  have hw : W ≤ sym 4 := by
    rintro _ ⟨X,hx,rfl⟩
    change star (C.symm X) = C.symm X
    rw [← map_star, show star X = X from hu hx]
  let c := fun i => color (D i)
  obtain ⟨small,both⟩ := supportCounts c
  have z (hz : ∀ X ∈ U, X * V = 0) :
      finrank ℝ U ≤ (upper (fun i j => c i = 1 ∧ c j = 1)).card := by
    rw [← dim]
    apply support_dim W hw
    rintro _ ⟨X,hx,rfl⟩ i j hn
    have right := congrArg C.symm (hz X hx)
    have left := congrArg star (hz X hx)
    rw [star_mul, show star X = X from hu hx, hv.star_eq, star_zero] at left
    have left' := congrArg C.symm left
    rw [map_mul, fd, map_zero] at right left'
    rw [cf] at hn
    have r := congrArg (fun Z : Four => Z i j) right
    have l := congrArg (fun Z : Four => Z i j) left'
    simp only [mul_diagonal, diagonal_mul, Matrix.zero_apply, mul_eq_zero, hn, or_false, false_or] at r l
    simp [c, color, r, l]
  constructor
  · intro hz hn
    apply (z hz).trans; apply small
    by_contra! ha
    apply hn
    apply hv.eigenvalues_eq_zero_iff.mp
    funext i
    have := ha i
    change D i = 0
    simp only [c,color] at this
    split_ifs at this <;> first | assumption | contradiction
  rintro ⟨hp,hm⟩
  have hn : ∃ i, D i < 0 := by
    by_contra! hn; exact hp (hv.posSemidef_iff_eigenvalues_nonneg.mpr hn)
  have hq : ∃ i, 0 < D i := by
    by_contra! hq
    apply hm
    rw [e, ← map_neg, diagonal_neg]
    exact (show (diagonal (fun i => - D i)).PosSemidef from posSemidef_diagonal_iff.mpr (fun i => neg_nonneg.mpr (hq i))).mul_mul_conjTranspose_same hv.eigenvectorUnitary.val
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj⟩ := hq
  obtain ⟨b1,b2⟩ := both ⟨i,by simp [c,color,hi]⟩ ⟨j,by simp [c,color,hj.not_gt,hj.ne']⟩
  refine ⟨fun hz => (z hz).trans b1, fun ha => ?_⟩
  rw [← dim]
  refine le_trans (support_dim W hw _ ?_) b2
  rintro _ ⟨X,hx,rfl⟩ a b hn
  have t := congrArg C.symm (ha X hx)
  rw [map_add,map_mul,map_mul,fd,map_zero] at t
  rw [cf] at hn
  have q := congrArg (fun Z : Four => Z a b) t
  simp only [Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.zero_apply] at q
  rw [mul_comm (D a), ← mul_add] at q
  have m := (mul_eq_zero.mp q).resolve_left hn
  have : D b = -D a := by linarith
  rcases lt_trichotomy (D a) 0 with ha|ha|ha
  · simp [c, color, this, ha, ha.ne, ha.not_gt]
  · simp [c, color, this, ha]
  · simp [c, color, this, ha, ha.not_gt, ha.ne']

end PF01
