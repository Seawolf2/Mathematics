module
public import PF01.Basic

/-! Graph factors with an arbitrary positive row and column scaling. -/
@[expose] public section
noncomputable section
open Finset Matrix Module
namespace PF01
variable {a b d : ℕ} {ι κ : Type}

def pack (f : Fin d ↪ Fin a × Fin b) (x : Vec d) : Matrix (Fin a) (Fin b) ℝ :=
  Matrix.of fun i j => Function.extend f x 0 (i,j)

theorem pack_norm (f : Fin d ↪ Fin a × Fin b) (x y : Vec d) :
    (∑ i, ∑ j, (pack f x i j - pack f y i j)^2) = ∑ i, (x i - y i)^2 := by
  symm
  let g := fun ij : Fin a × Fin b => (pack f x ij.1 ij.2 - pack f y ij.1 ij.2)^2
  rw [show (∑ i, ∑ j, (pack f x i j - pack f y i j)^2) = ∑ ij, g ij from
    (Fintype.sum_prod_type g).symm]
  apply Fintype.sum_of_injective f f.injective
  · intro p hp
    simp [g,pack,Function.extend_apply' _ _ _ hp]
  · intro i; simp [g,pack,f.injective.extend_apply]

def grX (e : Fin (a+b) ≃ Fin a ⊕ Fin b) (Z : Matrix (Fin a) (Fin b) ℝ) :
    Matrix (Fin (a+b)) (Fin b) ℝ :=
  Matrix.of fun i j => Sum.elim (fun l => Z l j) (fun l => if l = j then 1 else 0) (e i)

def grY (e : Fin (a+b) ≃ Fin a ⊕ Fin b) (Z : Matrix (Fin a) (Fin b) ℝ) :
    Matrix (Fin (a+b)) (Fin a) ℝ :=
  Matrix.of fun i j => Sum.elim (fun l => if l = j then 1 else 0) (fun l => -Z j l) (e i)

theorem graph_inner (e : Fin (a+b) ≃ Fin a ⊕ Fin b) (U V : Matrix (Fin a) (Fin b) ℝ) :
    (grY e V)ᴴ * grX e U = U - V := by
  ext i j
  let g := fun k : Fin a ⊕ Fin b =>
    Sum.elim (fun l => if l = i then (1:ℝ) else 0) (fun l => -V i l) k *
    Sum.elim (fun l => U l j) (fun l => if l = j then 1 else 0) k
  simp only [Matrix.mul_apply,conjTranspose_apply, star_trivial]
  change (∑ k, g (e k)) = U i j - V i j
  rw [e.sum_comp, Fintype.sum_sum_type]
  simp [g,sub_eq_add_neg]

theorem gram_trace (X : Matrix (Fin d) (Fin b) ℝ) (Y : Matrix (Fin d) (Fin a) ℝ) :
    trace (X * Xᴴ * (Y * Yᴴ)) = ∑ i, ∑ j, ((Yᴴ * X) i j)^2 := by
  have eq : trace (X * Xᴴ * (Y * Yᴴ)) = trace ((Yᴴ * X) * (Yᴴ * X)ᴴ) := by
    rw [← Matrix.mul_assoc, trace_mul_cycle, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [eq]
  simp [trace,Matrix.mul_apply,sq,mul_comm]

theorem graph_bound (M : Matrix ι κ ℝ) (w : ι → ℝ) (z : κ → ℝ) (X : ι → Vec d)
    (Y : κ → Vec d) (hw : ∀ i, 0 ≤ w i) (hz : ∀ j, 0 ≤ z j)
    (h : ∀ i j, w i * z j * (∑ l, (X i l - Y j l)^2) = M i j)
    (hsize : d ≤ a*b) (hp : 0 < a+b) : Feasible M (a+b) := by
  obtain ⟨f⟩ : Nonempty (Fin d ↪ Fin a × Fin b) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  let e := (Fintype.equivFinOfCardEq (α := Fin a ⊕ Fin b) (n := a+b) (by simp)).symm
  let R := fun i => grX e (pack f (X i))
  let S := fun j => grY e (pack f (Y j))
  refine ⟨hp,fun i => w i • (R i * (R i)ᴴ), fun j => z j • (S j * (S j)ᴴ),
    fun i => (posSemidef_self_mul_conjTranspose _).smul (hw i),
    fun j => (posSemidef_self_mul_conjTranspose _).smul (hz j), ?_⟩
  intro i j
  rw [Matrix.smul_mul, Matrix.mul_smul,trace_smul, trace_smul, gram_trace]
  simp only [S,R,graph_inner,Matrix.sub_apply,pack_norm,smul_eq_mul]
  rw [← mul_assoc, h]

end PF01
