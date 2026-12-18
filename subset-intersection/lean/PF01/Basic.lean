module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! Real trace factorizations, incidence rank and the PF-01 indexing. -/
@[expose] public section
noncomputable section
open Finset Matrix Module
open scoped MatrixOrder
namespace PF01

abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Slice (n k : ℕ) := {I : Finset (Fin n) // I.card = k}

variable {n k l r : ℕ} {ι κ : Type}

def bits (s : Finset (Fin n)) : Vec n := fun i => if i ∈ s then 1 else 0

def inc (n k : ℕ) : Vec n →ₗ[ℝ] (Slice n k → ℝ) where
  toFun x s := ∑ i ∈ s.val, x i
  map_add' x y := by ext; simp [sum_add_distrib]
  map_smul' c x := by ext; simp [mul_sum]

def meet (n k l : ℕ) : Matrix (Slice n k) (Slice n l) ℝ :=
  Matrix.of fun s t => ↑(s.val ∩ t.val).card

abbrev problem (n : ℕ) := meet n (n/2) (n-n/2)

theorem inc_bits (s : Slice n k) (t : Slice n l) :
    inc n k (bits t.val) s = meet n k l s t := by
  change (∑ i ∈ s.val, if i ∈ t.val then (1:ℝ) else 0) = ↑(s.val ∩ t.val).card
  rw [sum_boole, show s.val.filter (· ∈ t.val) = s.val ∩ t.val by ext; simp]

theorem bits_insert {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) :
    bits (insert i s) = Pi.single i 1 + bits s := by
  ext j
  by_cases h : j = i
  · subst j; simp [bits, hi]
  · simp [bits, h]

theorem bits_compl (s : Finset (Fin n)) : bits sᶜ = 1 - bits s := by
  ext i
  simp [bits]; split <;> norm_num

theorem sum_bits (s : Finset (Fin n)) : ∑ i, bits s i = (s.card : ℝ) := by
  simp [bits]

theorem single_expand (x : Vec n) : (∑ i, x i • (Pi.single i 1 : Vec n)) = x := by
  ext j; simp [Pi.single_apply]

theorem bits_expand (s : Finset (Fin n)) :
    (∑ i ∈ s, (Pi.single i 1 : Vec n)) = bits s := by
  ext j; simp [Pi.single_apply, bits]

theorem getSlice (h : k ≤ n) : Nonempty (Slice n k) := by
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k) (by simpa)
  exact ⟨s, hs⟩

theorem commonBase (hk : 0 < k) (hn : k < n) (i j : Fin n) :
    ∃ s : Finset (Fin n), s.card + 1 = k ∧ i ∉ s ∧ j ∉ s := by
  have hh : (k-1) ≤ ({i,j}ᶜ : Finset (Fin n)).card := by
    rw [card_compl, Fintype.card_fin]
    have := card_insert_le i ({j} : Finset (Fin n))
    rw [card_singleton] at this; omega
  obtain ⟨s, hs, h⟩ := exists_subset_card_eq hh
  exact ⟨s, by omega, fun hi => (mem_compl.mp (hs hi)) (by simp),
    fun hj => (mem_compl.mp (hs hj)) (by simp)⟩

theorem inc_inj (hk : 0 < k) (hn : k < n) : Function.Injective (inc n k) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have hz (s : Finset (Fin n)) (hs : s.card = k) : ∑ i ∈ s, x i = 0 :=
    congrFun hx ⟨s,hs⟩
  have eq (i j : Fin n) : x i = x j := by
    obtain ⟨s,h,hi,hj⟩ := commonBase hk hn i j
    have a := hz (insert i s) (by rw [card_insert_of_notMem hi, h])
    have b := hz (insert j s) (by rw [card_insert_of_notMem hj, h])
    rw [sum_insert hi] at a
    rw [sum_insert hj] at b
    linarith
  obtain ⟨s,hs⟩ := (getSlice hn.le).some
  ext i
  have a : ∑ j ∈ s, x j = ∑ _j ∈ s, x i := sum_congr rfl fun j _ => eq j i
  rw [hz _ hs, sum_const, hs, nsmul_eq_mul] at a
  exact (mul_eq_zero.mp a.symm).resolve_left (by positivity)

theorem span_bits (hk : 0 < k) (hn : k < n) :
    Submodule.span ℝ (Set.range (fun s : Slice n k => bits s.val)) = ⊤ := by
  by_contra h
  obtain ⟨f,hf,hk'⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  have z : inc n k (fun i => f (Pi.single i 1)) = 0 := by
    ext s; change (∑ i ∈ s.val, f (Pi.single i 1)) = 0
    rw [← map_sum, bits_expand]
    exact hk' (Submodule.subset_span (Set.mem_range_self s))
  have e := inc_inj hk hn (z.trans (map_zero _).symm)
  apply hf
  apply LinearMap.ext
  intro x
  rw [← single_expand x, map_sum]
  exact sum_eq_zero fun i _ => by rw [map_smul, show f (Pi.single i 1) = 0 from congrFun e i, smul_zero]

theorem mapped_span {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f : E →ₗ[ℝ] F) (x : ι → E) :
    (Submodule.span ℝ (Set.range x)).map f = Submodule.span ℝ (Set.range (f ∘ x)) := by
  rw [Submodule.map_span, Set.range_comp]

theorem range_bits {E : Type} [AddCommGroup E] [Module ℝ E]
    (f : Vec n →ₗ[ℝ] E) (hk : 0 < k) (hn : k < n) :
    LinearMap.range f =
      Submodule.span ℝ (Set.range (fun s : Slice n k => f (bits s.val))) := by
  rw [LinearMap.range_eq_map, ← span_bits hk hn, mapped_span]; rfl

theorem rank_meet (hk : 0 < k) (hn : k < n) (hl : 0 < l) (hm : l < n) :
    (meet n k l).rank = n := by
  have eq : (meet n k l).col = fun t => inc n k (bits t.val) := by
    funext t s; exact (inc_bits s t).symm
  rw [← Matrix.finrank_span_range_col, eq, ← range_bits _ hl hm,
    LinearMap.finrank_range_of_inj (inc_inj hk hn)]
  simp [Vec]

theorem rank_problem (hn : 2 ≤ n) : (problem n).rank = n :=
  rank_meet (by omega) (by omega) (by omega) (by omega)

structure Factors (M : Matrix ι κ ℝ) (A : ι → Mat r) (B : κ → Mat r) : Prop where
  left : ∀ i, (A i).PosSemidef
  right : ∀ j, (B j).PosSemidef
  pair : ∀ i j, trace (A i * B j) = M i j

def Feasible (M : Matrix ι κ ℝ) (r : ℕ) : Prop :=
  0 < r ∧ ∃ (A : ι → Mat r) (B : κ → Mat r), Factors M A B

open Classical in
def psdRank (M : Matrix ι κ ℝ) : ℕ :=
  if h : ∃ r, Feasible M r then Nat.find h else 0

theorem rank_spec {M : Matrix ι κ ℝ} (h : ∃ r, Feasible M r) :
    Feasible M (psdRank M) := by
  classical
  rw [psdRank, dite_eq_left h]; exact Nat.find_spec h

theorem rank_le {M : Matrix ι κ ℝ} (h : Feasible M r) : psdRank M ≤ r := by
  classical
  rw [psdRank, dite_eq_left (show ∃ r, Feasible M r from ⟨_,h⟩)]
  exact Nat.find_min' _ h

theorem feasible_meet (hn : 0 < n) (k l : ℕ) : Feasible (meet n k l) n := by
  refine ⟨hn, fun s => diagonal (bits s.val), fun t => diagonal (bits t.val), ?_, ?_, ?_⟩
  · intro s; rw [posSemidef_diagonal_iff]; intro i; simp [bits]; split <;> norm_num
  · intro s; rw [posSemidef_diagonal_iff]; intro i; simp [bits]; split <;> norm_num
  · intro s t
    rw [diagonal_mul_diagonal, trace_diagonal, ← inc_bits]
    change _ = ∑ i ∈ s.val, bits t.val i
    simp [bits, ← ite_and, and_comm]
    congr 1; ext; simp

theorem rank_sub {ι' κ' : Type} {M : Matrix ι κ ℝ} {N : Matrix ι' κ' ℝ}
    (a : ι' → ι) (b : κ' → κ) (h : ∀ i j, M (a i) (b j) = N i j)
    (hm : ∃ r, Feasible M r) : psdRank N ≤ psdRank M := by
  obtain ⟨hr,A,B,H⟩ := rank_spec hm
  exact rank_le ⟨hr, A ∘ a, B ∘ b, fun i => H.left (a i), fun j => H.right (b j),
    fun i j => (H.pair _ _).trans (h i j)⟩

def up (s : Slice n k) : Slice (n+1) k :=
  ⟨s.val.map Fin.castSuccEmb, by rw [card_map, s.property]⟩

theorem last_not (s : Slice n k) : Fin.last n ∉ (up s).val := by
  simp [up, Fin.ext_iff]; intros; omega

def plus (s : Slice n k) : Slice (n+1) (k+1) :=
  ⟨insert (Fin.last n) (up s).val, by rw [card_insert_of_notMem (last_not s), (up s).property]⟩

theorem plus_up (s : Slice n k) (t : Slice n l) :
    meet (n+1) (k+1) l (plus s) (up t) = meet n k l s t := by
  have e : (plus s).val ∩ (up t).val = (up s).val ∩ (up t).val := by
    ext i; simp only [plus, mem_inter, mem_insert]; have := last_not t; grind
  simp only [meet, of_apply, e]
  simp only [up, ← map_inter, card_map]

theorem up_plus (s : Slice n k) (t : Slice n l) :
    meet (n+1) k (l+1) (up s) (plus t) = meet n k l s t := by
  simpa [meet, inter_comm] using plus_up t s

theorem monotone_step (n : ℕ) : psdRank (problem n) ≤ psdRank (problem (n+1)) := by
  unfold problem
  by_cases h : (n+1)/2 = n/2
  · rw [h, show n + 1 - n / 2 = n - n / 2 + 1 by omega]
    exact rank_sub up plus up_plus ⟨_, feasible_meet (by omega) _ _⟩
  · rw [show (n+1)/2 = n/2 + 1 by omega, show n + 1 - (n/2 + 1) = n - n/2 by omega]
    exact rank_sub plus up plus_up ⟨_, feasible_meet (by omega) _ _⟩

theorem orthogonal {A B : Mat r} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hz : trace (A * B) = 0) : A * B = 0 := by
  let X := CFC.sqrt A
  have hx : Xᴴ = X := (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  have hxx : X * X = A := CFC.sqrt_mul_sqrt_self A ha.nonneg
  have e : X * B * Xᴴ = 0 := by
    apply (hb.mul_mul_conjTranspose_same X).trace_eq_zero_iff.mp
    rw [trace_mul_cycle, hx, hxx, hz]
  let Y := CFC.sqrt B
  have hy : Yᴴ = Y := (CFC.sqrt_nonneg B).posSemidef.isHermitian.eq
  have hyy : Y * Y = B := CFC.sqrt_mul_sqrt_self B hb.nonneg
  have e' : X * Y = 0 := by
    apply trace_mul_conjTranspose_self_eq_zero_iff.mp
    rw [conjTranspose_mul, hy, Matrix.mul_assoc, ← Matrix.mul_assoc Y, hyy,
      ← Matrix.mul_assoc, e, trace_zero]
  rw [← hxx, ← hyy, Matrix.mul_assoc, ← Matrix.mul_assoc X Y, e', zero_mul, mul_zero]

theorem rank_orthogonal {A B : Mat r} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hz : trace (A * B) = 0) : A.rank + B.rank ≤ r := by
  simpa [orthogonal ha hb hz] using Matrix.rank_mul_ge A B

theorem Factors.congruence {M : Matrix ι κ ℝ} {A : ι → Mat r} {B : κ → Mat r}
    (h : Factors M A B) (S T : Mat r) (_hst : S * T = 1) (hts : T * S = 1) :
    Factors M (fun i => S * A i * Sᴴ) (fun j => Tᴴ * B j * T) where
  left i := (h.left i).mul_mul_conjTranspose_same S
  right j := (h.right j).conjTranspose_mul_mul_same T
  pair i j := by
    have h' : Sᴴ * Tᴴ = 1 := by rw [← conjTranspose_mul, hts, conjTranspose_one]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ Tᴴ, h', one_mul]
    rw [← Matrix.mul_assoc (A i), ← Matrix.mul_assoc, trace_mul_cycle, hts, one_mul, h.pair]

end PF01
