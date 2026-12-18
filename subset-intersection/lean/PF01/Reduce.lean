module
public import PF01.Spectral
public import PF01.Slice

/-! Reduction to one possible nonlinear direction and normalization. -/
@[expose] public section
noncomputable section
open Matrix Module Finset
open scoped MatrixOrder
namespace PF01
variable {n k l : ℕ} {A : Slice n k → Four} {B : Slice n l → Four}

theorem flipMeet (h : Factors (meet n k l) A B) : Factors (meet n l k) B A := by
  have eq : (meet n k l)ᵀ = meet n l k := by ext; simp [meet, inter_comm]
  rw [← eq]; exact h.flip

theorem liftSide (h : Factors (meet n k l) A B)
    (hk : 0 < k) (kn : k < n) (_hl : 0 < l) (_ln : l < n) :
    ∃ X : Vec n →ₗ[ℝ] Four, ∀ s, A s - X (bits s.val) ∈
      space A ⊓ LinearMap.ker (probe B) := by
  let f := (probe B).domRestrict (space A)
  have eq : LinearMap.range f = LinearMap.range (inc n l) := by
    have a : probe B ∘ A = fun s => inc n l (bits s.val) := by
      funext s t; exact ((flipMeet h).pair t s).trans (inc_bits t s).symm
    rw [LinearMap.range_domRestrict, space, mapped_span, a, ← range_bits _ hk kn]
  let j := (inc n l).codRestrict (LinearMap.range f) (by intro x; rw [eq]; exact ⟨_,rfl⟩)
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict f)
  refine ⟨(space A).subtype.comp (g.comp j), fun s => ?_⟩
  refine ⟨(space A).sub_mem (inSpace A s) (g (j (bits s.val))).property, ?_⟩
  apply LinearMap.mem_ker.mpr
  rw [map_sub, sub_eq_zero]
  have u := DFunLike.congr_fun hg (j (bits s.val))
  have v := congrArg Subtype.val u
  exact (show probe B (A s) = inc n l (bits s.val) by
    funext t; exact ((flipMeet h).pair t s).trans (inc_bits t s).symm).trans v.symm

theorem rigid (h : Factors (meet n k l) A B)
    (hk : 0 < k) (kn : k < n) (hl : 0 < l) (ln : l < n)
    (dim : finrank ℝ (space A) ≤ n) :
    ∃ X : Vec n →ₗ[ℝ] Four, ∀ s, A s = X (bits s.val) := by
  obtain ⟨X,hx⟩ := liftSide h hk kn hl ln
  have d := nullity (space A) (probe B)
  rw [probe_rank (flipMeet h), rank_meet hl ln hk kn] at d
  have z : space A ⊓ LinearMap.ker (probe B) = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  exact ⟨X,fun s => sub_eq_zero.mp (show A s - X (bits s.val) ∈ (⊥ : Submodule ℝ Four)
    from z ▸ hx s)⟩

theorem lineLift (h : Factors (meet n k l) A B)
    (hk : 0 < k) (kn : k < n) (hl : 0 < l) (ln : l < n)
    (dim : finrank ℝ (space B) ≤ n+1) :
    ∃ (Y : Vec n →ₗ[ℝ] Four) (V : Four) (t : Slice n l → ℝ),
    V ∈ sym 4 ∧ (∀ s, trace (A s * V) = 0) ∧ ∀ s, B s = Y (bits s.val) + t s • V := by
  obtain ⟨Y,hy⟩ := liftSide (flipMeet h) hl ln hk kn
  have d := nullity (space B) (probe A)
  rw [probe_rank h, rank_meet hk kn hl ln] at d
  let K := space B ⊓ LinearMap.ker (probe A)
  have z : finrank ℝ K ≤ 1 := by unfold K; omega
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp z
  choose t ht using fun s => hv ⟨_,hy s⟩
  refine ⟨Y,v.val,t,symSpace h.right v.property.1,
    fun s => congrFun (LinearMap.mem_ker.mp v.property.2) s,fun s => ?_⟩
  have a : t s • v.val = B s - Y (bits s.val) := congrArg Subtype.val (ht s)
  rw [a]; abel

abbrev m8 := meet 8 4 4
structure Model (A B : Half → Four) (X Y : Vec 8 →ₗ[ℝ] Four) (V : Four) (t : Half → ℝ) : Prop where
  fact : Factors m8 A B
  left : ∀ s, A s = X (bits s.val)
  right : ∀ s, B s = Y (bits s.val) + t s • V
  symV : V ∈ sym 4
  perp : ∀ s, trace (A s * V) = 0

abbrev HasModel := ∃ A B X Y V t, Model A B X Y V t

theorem eightModel {A B : Half → Four} (h : Factors m8 A B)
    (a : finrank ℝ (space A) ≤ 8) (b : finrank ℝ (space B) ≤ 9) : HasModel := by
  obtain ⟨X,hx⟩ := rigid h (by decide) (by decide) (by decide) (by decide) a
  obtain ⟨Y,V,t,hs,hv,hy⟩ := lineLift h (by decide) (by decide) (by decide) (by decide) b
  exact ⟨A,B,X,Y,V,t,h,hx,hy,hs,hv⟩

def append (c : ℝ) : Vec 8 →ₗ[ℝ] Vec 9 where
  toFun x := Fin.lastCases (motive := fun _ => ℝ) (c * ∑ i, x i) x
  map_add' x y := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [Pi.add_apply, Fin.lastCases_last, Fin.lastCases_castSucc,sum_add_distrib,mul_add]
  map_smul' a x := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [Pi.smul_apply, Fin.lastCases_last, Fin.lastCases_castSucc, RingHom.id_apply, smul_eq_mul, ← mul_sum]; ring

theorem append_zero (s : Half) : bits (up s).val = append 0 (bits s.val) := by
  funext i; refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [bits,last_not,append, LinearMap.coe_mk,AddHom.coe_mk,Fin.lastCases_last, ite_false,zero_mul]
  · simp [bits,up,append]

theorem append_one (s : Half) : bits (plus s).val = append (1/4) (bits s.val) := by
  funext i; refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [show append (1/4) (bits s.val) (Fin.last 8) = 1 by
      simp only [append,LinearMap.coe_mk,AddHom.coe_mk,Fin.lastCases_last,sum_bits,s.property]; norm_num]
    simp [bits,plus]
  · simp only [bits,plus,up,append,LinearMap.coe_mk,AddHom.coe_mk,Fin.lastCases_castSucc,mem_insert,Fin.castSucc_ne_last,false_or]; simp

theorem nineModel {A : Slice 9 4 → Four} {B : Slice 9 5 → Four}
    (h : Factors (problem 9) A B) : HasModel := by
  have h' : Factors (meet 9 4 5) A B := h
  have a := h.pair_bound
  rw [rank_problem (by decide)] at a
  have d : finrank ℝ (sym 4) ≤ 10 := dimSym
  have f : Factors m8 (A ∘ up) (B ∘ plus) :=
    ⟨fun i => h.left _,fun j => h.right _,fun i j => (h'.pair _ _).trans (up_plus i j)⟩
  by_cases ha : finrank ℝ (space A) ≤ 9
  · obtain ⟨X,hx⟩ := rigid h' (by decide) (by decide) (by decide) (by decide) ha
    obtain ⟨Y,V,t,hs,hv,hy⟩ := lineLift h' (by decide) (by decide) (by decide) (by decide)
      ((Submodule.finrank_mono (symSpace h.right)).trans d)
    exact ⟨_,_,X.comp (append 0),Y.comp (append (1/4)),V,t ∘ plus,f,
      fun s => by simp only [Function.comp_apply,hx,append_zero,LinearMap.comp_apply],
      fun s => by simp only [Function.comp_apply,hy,append_one,LinearMap.comp_apply],hs,fun s => hv _⟩
  · obtain ⟨X,hx⟩ := rigid (flipMeet h') (by decide) (by decide) (by decide) (by decide) (by omega)
    obtain ⟨Y,V,t,hs,hv,hy⟩ := lineLift (flipMeet h') (by decide) (by decide) (by decide) (by decide)
      ((Submodule.finrank_mono (symSpace h.left)).trans d)
    exact ⟨_,_,X.comp (append (1/4)),Y.comp (append 0),V,t ∘ up,flipMeet f,
      fun s => by simp only [Function.comp_apply,hx,append_one,LinearMap.comp_apply],
      fun s => by simp only [Function.comp_apply,hy,append_zero,LinearMap.comp_apply],hs,fun s => hv _⟩

end PF01
