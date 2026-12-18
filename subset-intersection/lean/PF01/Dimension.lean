module
public import PF01.Basic

/-! Dimension estimates for real symmetric matrix spaces. -/
@[expose] public section
noncomputable section
open Matrix Module Finset
open scoped MatrixOrder
namespace PF01
variable {ι κ : Type} {r : ℕ}

section
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F]

theorem nullity (U : Submodule ℝ E) (f : E →ₗ[ℝ] F) :
    finrank ℝ (U.map f) + finrank ℝ (U ⊓ LinearMap.ker f : Submodule ℝ E) = finrank ℝ U := by
  have a := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at a
  exact a

omit [FiniteDimensional ℝ E] in
theorem dimLine (v : E) : finrank ℝ (Submodule.span ℝ ({v} : Set E)) ≤ 1 := by
  by_cases h : v = 0
  · rw [Submodule.span_singleton_eq_bot.mpr h, finrank_bot]; omega
  · rw [finrank_span_singleton h]

theorem dimInsert (v : E) (U : Submodule ℝ E) :
    finrank ℝ (Submodule.span ℝ {v} ⊔ U : Submodule ℝ E) ≤ 1 + finrank ℝ U := by
  have := (Submodule.span ℝ {v}).finrank_sup_add_finrank_inf_eq U
  have := dimLine v
  omega

theorem dimPair (v w : E) : finrank ℝ (Submodule.span ℝ ({v,w} : Set E)) ≤ 2 := by
  rw [Submodule.span_insert]
  exact (dimInsert _ _).trans (Nat.add_le_add_left (dimLine w) 1)
end

def sym (r : ℕ) : Submodule ℝ (Mat r) where
  carrier := {M | star M = M}
  add_mem' {a b} ha hb := by change star (a + b) = a+b; rw [star_add, ha, hb]
  zero_mem' := star_zero _
  smul_mem' c M h := by change star (c • M) = c • M; rw [star_smul, h, star_trivial]

def space (A : ι → Mat r) := Submodule.span ℝ (Set.range A)

theorem inSpace (A : ι → Mat r) (i : ι) : A i ∈ space A :=
  Submodule.subset_span (Set.mem_range_self i)

theorem symSpace {A : ι → Mat r} (h : ∀ i, (A i).PosSemidef) : space A ≤ sym r :=
  Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (h i).isHermitian.eq)

def probe (A : ι → Mat r) : Mat r →ₗ[ℝ] (ι → ℝ) where
  toFun X i := trace (A i * X)
  map_add' X Y := by ext; simp [mul_add]
  map_smul' c X := by ext; simp

theorem probe_zero {A : ι → Mat r} {X : Mat r} (hx : X ∈ LinearMap.ker (probe A))
    {Y : Mat r} (hy : Y ∈ space A) : trace (Y * X) = 0 := by
  change Y ∈ Submodule.span ℝ _ at hy
  induction hy using Submodule.span_induction with
  | mem y h => obtain ⟨i,rfl⟩ := h; exact congrFun (LinearMap.mem_ker.mp hx) i
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, trace_add, ha, hb, add_zero]
  | smul a b _ hb => rw [smul_mul, trace_smul, hb, smul_zero]

theorem probe_rank {M : Matrix ι κ ℝ} {A : ι → Mat r} {B : κ → Mat r}
    (h : Factors M A B) : finrank ℝ ((space B).map (probe A)) = M.rank := by
  have e : probe A ∘ B = M.col := by funext j i; exact h.pair i j
  rw [space, mapped_span, e, Matrix.finrank_span_range_col]

theorem Factors.flip {M : Matrix ι κ ℝ} {A : ι → Mat r} {B : κ → Mat r}
    (h : Factors M A B) : Factors (Mᵀ) B A :=
  ⟨h.right, h.left, fun i j => (trace_mul_comm _ _).trans (h.pair j i)⟩

theorem Factors.lower [Finite ι] [Finite κ] {M : Matrix ι κ ℝ} {A : ι → Mat r} {B : κ → Mat r}
    (h : Factors M A B) : M.rank ≤ finrank ℝ (space A) ∧ M.rank ≤ finrank ℝ (space B) := by
  constructor
  · rw [← rank_transpose, ← probe_rank h.flip]; exact Submodule.finrank_map_le _ _
  · rw [← probe_rank h]; exact Submodule.finrank_map_le _ _

theorem sym_non_degenerate {X : Mat r} (h : X ∈ sym r) (hx : trace (X * X) = 0) : X = 0 := by
  have he : Xᴴ = X := h
  exact trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [he, hx])

theorem Factors.pair_bound {M : Matrix ι κ ℝ} {A : ι → Mat r} {B : κ → Mat r}
    (h : Factors M A B) :
    finrank ℝ (space A) + finrank ℝ (space B) ≤ finrank ℝ (sym r) + M.rank := by
  let K := space B ⊓ LinearMap.ker (probe A)
  have hz : space A ⊓ K = ⊥ := by
    apply eq_bot_iff.mpr
    intro X hx
    exact sym_non_degenerate (symSpace h.left hx.1) (probe_zero hx.2.2 hx.1)
  have eq := (space A).finrank_sup_add_finrank_inf_eq K
  rw [hz, finrank_bot] at eq
  have le : space A ⊔ K ≤ sym r := sup_le (symSpace h.left) (inf_le_left.trans (symSpace h.right))
  have b := nullity (space B) (probe A)
  rw [probe_rank h] at b
  change M.rank + finrank ℝ K = _ at b
  have := Submodule.finrank_mono le
  omega

def upper (P : Fin r → Fin r → Prop) [DecidableRel P] :=
  (univ : Finset (Fin r × Fin r)).filter fun x => x.1 ≤ x.2 ∧ P x.1 x.2

theorem support_dim (U : Submodule ℝ (Mat r)) (hu : U ≤ sym r)
    (P : Fin r → Fin r → Prop) [DecidableRel P]
    (hs : ∀ X ∈ U, ∀ i j, X i j ≠ 0 → P i j) :
    finrank ℝ U ≤ (upper P).card := by
  let f : U →ₗ[ℝ] (↥(upper P) → ℝ) :=
    { toFun := fun X p => X.val p.val.1 p.val.2
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro X hX
    have z (i j : Fin r) (h : i ≤ j) : X.val i j = 0 := by
      by_contra hn
      exact hn (congrFun hX ⟨(i,j),mem_filter.mpr ⟨mem_univ _, h, hs _ X.property i j hn⟩⟩)
    have hx : X.val.IsHermitian := hu X.property
    apply Subtype.ext
    ext i j
    rcases le_total i j with h|h
    · exact z i j h
    · exact (hx.isSymm.apply j i).trans (z j i h)
  simpa using LinearMap.finrank_le_finrank_of_injective hf

theorem dimSym : finrank ℝ (sym r) ≤ r * (r+1) / 2 := by
  have h := support_dim (sym r) le_rfl (fun _ _ => True) (by simp)
  have e : upper (r:=r) (fun _ _ => True) =
      (univ.biUnion fun j : Fin r => (Iic j).image fun i => (i,j)) := by
    ext ⟨i,j⟩; simp [upper]
  rw [e] at h
  refine h.trans (card_biUnion_le.trans ?_)
  simp only [card_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).1), Fin.card_Iic, sum_add_distrib,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => i)]
  have a := sum_range_id_mul_two r
  have e : r * (r+1) = r * (r-1) + 2*r := by
    cases r <;> simp; ring
  omega

theorem Factors.rank_bound [Finite ι] [Finite κ] {M : Matrix ι κ ℝ} {A : ι → Mat r} {B : κ → Mat r}
    (h : Factors M A B) : M.rank ≤ r * (r+1) / 2 :=
  (h.lower.1.trans (Submodule.finrank_mono (symSpace h.left))).trans dimSym

end PF01
