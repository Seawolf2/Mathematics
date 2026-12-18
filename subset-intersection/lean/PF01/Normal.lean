module
public import PF01.Reduce

@[expose] public section
noncomputable section
open Matrix Finset Module
open scoped MatrixOrder
namespace PF01
variable {A B : Half → Four} {X Y : Vec 8 →ₗ[ℝ] Four} {V : Four} {t : Half → ℝ}

theorem rank8 : m8.rank = 8 := rank_meet (by decide) (by decide) (by decide) (by decide)

theorem total_unit (h : Factors m8 A B) {S : Four} (hs : ∀ s, A s + A (opp s) = S) :
    IsUnit S := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hz
  obtain ⟨v,hv,hz⟩ := exists_mulVec_eq_zero_iff.mpr hz
  have z (s : Half) : A s *ᵥ v = 0 := by
    apply (h.left s).dotProduct_mulVec_zero_iff.mp
    have g := congrArg (fun x => star v ⬝ᵥ x) hz
    rw [← hs s,add_mulVec] at g
    simp only [dotProduct_add, dotProduct_zero] at g
    have h1 := (h.left s).dotProduct_mulVec_nonneg v
    have h2 := (h.left (opp s)).dotProduct_mulVec_nonneg v
    exact le_antisymm (le_trans (le_add_of_nonneg_right h2) (le_of_eq g)) h1
  let W := vecMulVec v v
  have hw : W ∈ sym 4 := by
    change (vecMulVec v v)ᴴ = _
    ext; simp [W,vecMulVec_apply,mul_comm]
  have hn : W ≠ 0 := by
    intro he
    apply hv
    funext i
    have e := congrArg (fun Z : Four => Z i i) he
    simpa [W,vecMulVec_apply] using e
  have w : space A ≤ LinearMap.ker (LinearMap.mulRight ℝ W) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    change A s * vecMulVec v v = 0
    rw [mul_vecMulVec,z]; ext; simp
  have d := (spectralBounds W hw (space A) (symSpace h.left)).1 (fun _ hx => w hx) hn
  have l := h.lower.1
  rw [rank8] at l
  exact absurd (l.trans d) (by decide)

theorem Model.total (h : Model A B X Y V t) (s : Half) : A s + A (opp s) = X 1 := by
  rw [h.left,h.left,← map_add]
  simp only [opp,bits_compl, add_sub_cancel]

def congrMap (S : Four) : Four →ₗ[ℝ] Four where
  toFun M := S * M * Sᴴ
  map_add' x y := by simp [mul_add,add_mul]
  map_smul' c x := by simp

theorem normalize (hm : HasModel) :
    ∃ A B X Y V t, Model A B X Y V t ∧ X 1 = 1 := by
  obtain ⟨A,B,X,Y,V,t,h⟩ := hm
  let s : Half := (getSlice (by decide : 4 ≤ 8)).some
  have ps : (X 1).PosSemidef := by rw [← h.total s]; exact (h.fact.left _).add (h.fact.left _)
  let T := CFC.sqrt (X 1)
  let S := T⁻¹
  have eq : T * T = X 1 := CFC.sqrt_mul_sqrt_self _ ps.nonneg
  have ut : IsUnit T := (IsUnit.mul_iff.mp (show IsUnit (T*T) by
    rw [eq]; exact total_unit h.fact h.total)).1
  have hts : T * S = 1 := mul_nonsing_inv T ((isUnit_iff_isUnit_det T).mp ut)
  have hst : S * T = 1 := nonsing_inv_mul T ((isUnit_iff_isUnit_det T).mp ut)
  have ht : Tᴴ = T := (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq
  have hs : Sᴴ = S := (CFC.sqrt_nonneg (X 1)).posSemidef.inv.isHermitian.eq
  refine ⟨_,_,(congrMap S).comp X,(congrMap Tᴴ).comp Y,congrMap Tᴴ V,t,
    ⟨h.fact.congruence S T hst hts,?_,?_,?_,?_⟩,?_⟩
  · intro i; rw [h.left]; rfl
  · intro i
    rw [LinearMap.comp_apply, ← map_smul, ← map_add, ← h.right]
    change _ = Tᴴ * B i * Tᴴᴴ
    rw [conjTranspose_conjTranspose]
  · change (Tᴴ * V * Tᴴᴴ)ᴴ = Tᴴ * V * Tᴴᴴ
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, show Vᴴ = V from h.symV, Matrix.mul_assoc]
  · intro i
    change trace (S * A i * Sᴴ * (Tᴴ * V * Tᴴᴴ)) = 0
    simp only [ht, hs, Matrix.mul_assoc, ← Matrix.mul_assoc S T, hst, one_mul]
    rw [← Matrix.mul_assoc (A i), ← Matrix.mul_assoc, trace_mul_cycle, hts, one_mul, h.perp]
  · change S * X 1 * Sᴴ = 1
    rw [← eq, hs, ← Matrix.mul_assoc, hst, one_mul, hts]

theorem zero_pair (h : Factors m8 A B) (s : Half) : A (opp s) * B s = 0 := by
  apply orthogonal (h.left _) (h.right _)
  rw [h.pair]; simp [m8,meet,opp]

theorem normal_pair (h : Model A B X Y V t) (x : X 1 = 1) (s : Half) :
    B s = A s * (B s + B (opp s)) := by
  have a := zero_pair h.fact s
  have b : A s * B (opp s) = 0 := by
    apply orthogonal (h.fact.left _) (h.fact.right _)
    rw [h.fact.pair]; simp [m8,meet,opp]
  have r := congrArg (· * B s) (h.total s)
  rw [add_mul, a,add_zero,x,one_mul] at r
  rw [mul_add,b,add_zero,r]

theorem normal_indef (h : Model A B X Y V t) (x : X 1 = 1) (v : V ≠ 0) : Indef V := by
  let s : Half := (getSlice (by decide : 4 ≤ 8)).some
  have z : trace V = 0 := by
    calc
      _ = trace ((A s + A (opp s)) * V) := by rw [h.total,x,one_mul]
      _ = 0 := by rw [add_mul,trace_add,h.perp,h.perp,add_zero]
  exact ⟨fun p => v (p.trace_eq_zero_iff.mp z),
    fun p => v (neg_eq_zero.mp (p.trace_eq_zero_iff.mp (by rw [trace_neg,z,neg_zero])))⟩

theorem Model.range (h : Model A B X Y V t) : LinearMap.range X = space A := by
  rw [range_bits X (show 0 < 4 by decide) (show 4 < 8 by decide)]
  simp only [← h.left,space]

theorem Model.injective (h : Model A B X Y V t) : Function.Injective X := by
  have hh := X.finrank_range_add_finrank_ker
  rw [h.range] at hh
  have b := h.fact.lower.1
  rw [rank8] at b
  have d : finrank ℝ (Vec 8) = 8 := by simp [Vec]
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  rw [d] at hh
  exact Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left
    (show finrank ℝ (space A) + finrank ℝ (LinearMap.ker X) ≤ finrank ℝ (space A) + 0 by
      rw [hh,add_zero]; exact b))

end PF01
