module
public import PF01.Normal

/-! Replacing the varying complementary column sum by one fixed PSD matrix. -/
@[expose] public section
noncomputable section
open Matrix Module Finset
open scoped MatrixOrder
namespace PF01
variable {A B : Half → Four} {X Y : Vec 8 →ₗ[ℝ] Four} {V : Four} {t : Half → ℝ}

abbrev axis (V : Four) := Submodule.span ℝ ({V} : Set Four)
abbrev residual (X : Vec 8 →ₗ[ℝ] Four) (V : Four) :=
  (axis V).mkQ.comp ((LinearMap.mulRight ℝ V).comp X)

theorem residual_rank (h : Model A B X Y V t) (x : X 1 = 1) (v : V ≠ 0) :
    4 ≤ finrank ℝ (LinearMap.range (residual X V)) := by
  let f := LinearMap.mulRight ℝ V
  let K := space A ⊓ LinearMap.ker f
  have z := (spectralBounds V h.symV K (inf_le_left.trans (symSpace h.fact.left))).2
    (normal_indef h x v)
  have a : finrank ℝ K ≤ 3 := z.1 (fun _ hy => hy.2)
  have b := nullity (space A) f
  change _ + finrank ℝ K = finrank ℝ (space A) at b
  have l : 8 ≤ finrank ℝ (space A) := rank8 ▸ h.fact.lower.1
  have c := nullity ((space A).map f) (axis V).mkQ
  rw [Submodule.ker_mkQ] at c
  have d : finrank ℝ ((space A).map f ⊓ axis V : Submodule ℝ Four) ≤ 1 :=
    (Submodule.finrank_mono inf_le_right).trans (dimLine V)
  unfold residual
  rw [LinearMap.range_comp,LinearMap.range_comp,h.range]
  change 4 ≤ finrank ℝ (((space A).map f).map (axis V).mkQ)
  omega

theorem fixedTotal (h : Model A B X Y V t) (x : X 1 = 1) :
    ∃ H : Four, H.PosSemidef ∧ ∀ s, B s - A s * H ∈ axis V := by
  let q := (axis V).mkQ
  let F := q.comp (Y - (LinearMap.mulRight ℝ (Y 1)).comp X)
  let L := residual X V
  have qv : q V = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.mem_span_singleton_self _)
  have f (u : Vec 8) : F u = q (Y u - X u * Y 1) := rfl
  have g (u : Vec 8) : L u = q (X u * V) := rfl
  have f0 : F 1 = 0 := by rw [f,x,one_mul,sub_self,map_zero]
  have g0 : L 1 = 0 := by rw [g,x,one_mul,qv]
  let w := fun s => t s + t (opp s)
  have tot (s : Half) : B s + B (opp s) = Y 1 + w s • V := by
    rw [h.right,h.right,add_add_add_comm,← map_add,← add_smul]
    simp only [opp,bits_compl,add_sub_cancel,w]
  have fb (s : Half) : F (bits s.val) = q (B s - A s * Y 1) := by
    rw [f,← h.left,map_sub,map_sub,h.right,map_add,map_smul,qv,smul_zero,add_zero]
  have par (s : Half) : F (bits s.val) = w s • L (bits s.val) := by
    rw [fb,g,← h.left, normal_pair h x s,tot,mul_add,Matrix.mul_smul,
      add_sub_cancel_left,map_smul]
  obtain ⟨c,hc,pc⟩ : ∃ c : ℝ, F = c • L ∧ (Y 1 + c • V).PosSemidef := by
    by_cases v : V = 0
    · let s := (getSlice (by decide : 4 ≤ 8)).some
      refine ⟨w s,?_, by rw [← tot]; exact (h.fact.right _).add (h.fact.right _)⟩
      apply sub_eq_zero.mp
      apply LinearMap.range_eq_bot.mp
      rw [range_bits _ (show 0 < 4 by decide) (show 4 < 8 by decide)]
      apply eq_bot_iff.mpr
      apply Submodule.span_le.mpr
      rintro _ ⟨u,rfl⟩
      simp [par,g,v]
    have d := residual_rank h x v
    obtain ⟨c,hc⟩ := parallel F L f0 g0 d (fun s => ⟨w s,par s⟩)
    obtain ⟨s,hs⟩ : ∃ s : Half, L (bits s.val) ≠ 0 := by
      by_contra! hn
      have z : LinearMap.range L = ⊥ := by
        rw [range_bits L (show 0 < 4 by decide) (show 4 < 8 by decide)]
        apply eq_bot_iff.mpr
        apply Submodule.span_le.mpr
        rintro _ ⟨u,rfl⟩
        exact hn u
      change 4 ≤ finrank ℝ (LinearMap.range L) at d
      rw [z,finrank_bot] at d; omega
    have cs : c = w s := smul_left_injective ℝ hs
      ((DFunLike.congr_fun hc (bits s.val)).symm.trans (par s))
    refine ⟨c,hc,?_⟩
    rw [cs, ← tot]; exact (h.fact.right _).add (h.fact.right _)
  refine ⟨_,pc,fun s => ?_⟩
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change q (B s - A s * (Y 1 + c • V)) = 0
  rw [mul_add,Matrix.mul_smul,← sub_sub,map_sub,← fb,hc,LinearMap.smul_apply,
    g,← h.left,map_smul,sub_self]

theorem projections (h : Model A B X Y V t) (x : X 1 = 1) :
    ∀ s, A s * A s = A s := by
  obtain ⟨H,ph,m⟩ := fixedTotal h x
  let C := fun s => A s * H
  have f : Factors m8 A C := by
    refine ⟨h.fact.left, ?_, ?_⟩
    · intro s
      have sub : B s - A s * H ∈ sym 4 :=
        (show axis V ≤ sym 4 from Submodule.span_le.mpr (by simpa using h.symV)) (m s)
      have symm : star (A s * H) = A s * H :=
        ((sym 4).sub_mem_iff_right (symSpace h.fact.right (inSpace B s))).mp sub
      rw [star_mul, ph.isHermitian.star_eq,(h.fact.left s).isHermitian.star_eq] at symm
      exact (Commute.mul_nonneg (h.fact.left s).nonneg ph.nonneg symm.symm).posSemidef
    · intro s u
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (m u)
      have z := congrArg (fun Z : Four => trace (A s * Z)) hc
      simp only [Matrix.mul_smul, trace_smul,h.perp,smul_zero,mul_sub,trace_sub,h.fact.pair] at z
      exact (sub_eq_zero.mp z.symm).symm
  have tot (s : Half) : C s + C (opp s) = H := by
    unfold C; rw [← add_mul,h.total,x,one_mul]
  have uh := total_unit (flipMeet f) tot
  intro s
  have e := zero_pair f s
  change A (opp s) * (A s * H) = 0 at e
  have u : A (opp s) = 1 - A s := by rw [← x, ← h.total s,add_sub_cancel_left]
  rw [u,← Matrix.mul_assoc,sub_mul,one_mul] at e
  exact (sub_eq_zero.mp (uh.mul_left_inj.mp (e.trans (zero_mul H).symm))).symm

end PF01
