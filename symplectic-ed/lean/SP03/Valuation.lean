module
public import SP03.Equations
public import Mathlib.RingTheory.Derivation.Basic

/-! Algebraic non-escape argument. B n consists of elements of order at least n.
The two geometric inputs, a branch in a differential field and the approximation
by a Lie algebra element, are explicit hypotheses. -/
@[expose] public section
namespace SP03
open Matrix
variable {m : ℕ} {F : Type} [Field F] [Algebra ℚ F]

def md (D : Derivation ℚ F F) (X : Mat m F) : Mat m F := X.map D

theorem md_mul (D : Derivation ℚ F F) (A B : Mat m F) :
    md D (A*B) = md D A * B + A * md D B := by
  ext i j
  simp only [md, Matrix.map_apply, Matrix.mul_apply, map_sum, Derivation.leibniz,
    Matrix.add_apply, smul_eq_mul, Finset.sum_add_distrib]
  simp only [add_comm, _root_.mul_comm]

theorem md_std (D : Derivation ℚ F F) : md D (std m F) = 0 := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [md, std_blocks, Matrix.one_apply, apply_ite D]

theorem md_tangent {X : Mat m F} (D : Derivation ℚ F F) (sp : Sp X) :
    ∃ H, lie H ∧ md D X = X * H := by
  have h := congrArg (md D) (show Xᵀ * std m F * X = _ from sp)
  rw [md_mul, md_mul, md_std, mul_zero, add_zero,
      show md D Xᵀ = (md D X)ᵀ from rfl] at h
  let H := -(std m F * Xᵀ * std m F * md D X)
  have hx : X * H = md D X := by
    unfold H
    rw [mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sp_reverse sp,
      std_square, neg_mul, one_mul, neg_neg]
  refine ⟨H, ?_, hx.symm⟩
  rw [← hx, transpose_mul, Matrix.mul_assoc Hᵀ, Matrix.mul_assoc Hᵀ,
    ← Matrix.mul_assoc (Xᵀ * std m F),
    show Xᵀ * std m F * X = _ from sp] at h
  exact h

def value (U Y : Mat m F) := pairing (Y-U) (Y-U)

theorem envelope (D : Derivation ℚ F F) (U Y : Mat m F) :
    D (value U Y) = 2 * pairing (Y-U) (md D Y - md D U) := by
  simp only [value, pairing, trace, diag_apply, Matrix.mul_apply, transpose_apply,
    Matrix.sub_apply, md, Matrix.map_apply, map_sum, Derivation.leibniz,
    map_sub, smul_eq_mul, ← two_mul, Finset.mul_sum]

theorem data_derivative {Y U : Mat m F} (D : Derivation ℚ F F) (i j : Idx m)
    (t : ∃ H, lie H ∧ md D Y = Y * H) (u : md D U = single i j 1)
    (h : ∀ H, lie H → pairing (Y-U) (Y*H) = 0) :
    D (value U Y) = -(2 * (Y-U) i j) := by
  obtain ⟨H, hH, e⟩ := t
  rw [envelope, e, u]
  have z := h H hH
  unfold pairing at z ⊢
  rw [mul_sub, trace_sub, z, trace_mul_comm, trace_single_mul, one_smul,
    transpose_apply, zero_sub, mul_neg]

theorem scale_derivative {Y U : Mat m F} (D : Derivation ℚ F F) (e : F)
    (t : ∃ H, lie H ∧ md D Y = e • Y + Y * H) (u : md D U = 0)
    (h : ∀ H, lie H → pairing (Y-U) (Y*H) = 0) {A : Mat m F} (ha : lie A) :
    D (value U Y) = 2 * e * pairing (Y-U) (Y-Y*A) := by
  obtain ⟨H, hH, he⟩ := t
  rw [envelope, he, u, sub_zero]
  have z := h H hH
  have w := h A ha
  unfold pairing at z w ⊢
  rw [mul_add, trace_add, z, add_zero, mul_sub, trace_sub, w, sub_zero,
    Matrix.mul_smul, trace_smul, smul_eq_mul, mul_assoc]

/-- The order laws needed from Laurent series, with a nonzero
ramification index e. The Euler derivative is t d/dt. -/
structure OrderLaws (B : ℤ → AddSubgroup F) (E : Derivation ℚ F F) (e : F) : Prop where
  monotone : ∀ {i j : ℤ}, i ≤ j → B j ≤ B i
  product : ∀ {i j : ℤ} {x y : F}, x ∈ B i → y ∈ B j → x*y ∈ B (i+j)
  twice : ∀ {i : ℤ} {x : F}, 2*x ∈ B i → x ∈ B i
  index : e ∈ B 0
  euler : ∀ {i : ℤ} {x : F}, i ≤ 0 → E x ∈ B i → x ∈ B i

def entries (L : AddSubgroup F) (A : Mat m F) := ∀ i j, A i j ∈ L

/-- Differential-field version of the pole exclusion. No uniform upper bound
on the pole orders of the value is assumed. -/
theorem no_pole {B : ℤ → AddSubgroup F} {E : Derivation ℚ F F} {e : F}
    (laws : OrderLaws B E e) {Y U : Mat m F}
    (data : entries (B 0) U)
    (crit : ∀ H, lie H → pairing (Y-U) (Y*H) = 0)
    (radial : ∃ A, lie A ∧ entries (B 1) (Y-Y*A))
    (sc : ∃ H, lie H ∧ md E Y = e • Y + Y*H) (cu : md E U = 0)
    (partialD : ∀ i j, ∃ D : Derivation ℚ F F, md D U = single i j 1 ∧
      (∃ H, lie H ∧ md D Y = Y*H) ∧ ∀ k x, x ∈ B k → D x ∈ B k)
    (finite : ∃ n : ℕ, entries (B (-(n:ℤ))) Y) :
    entries (B 0) Y := by
  obtain ⟨A,ha,b⟩ := radial
  obtain ⟨n,hn⟩ := finite
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    apply ih
    let k : ℤ := -(n:ℤ)
    have v : value U Y ∈ B k := by
      apply laws.euler (by unfold k; omega)
      rw [scale_derivative E e sc cu crit ha, mul_assoc, two_mul]
      have hv : pairing (Y-U) (Y-Y*A) ∈ B k := by
        unfold pairing trace
        apply AddSubgroup.sum_mem
        intro i _
        simp only [diag_apply, Matrix.mul_apply, transpose_apply, Matrix.sub_apply]
        apply AddSubgroup.sum_mem
        intro j _
        have h1 := (B (-((n+1:ℕ):ℤ))).sub_mem (hn j i)
          (laws.monotone (by omega : -((n+1:ℕ):ℤ) ≤ 0) (data j i))
        have h2 := laws.product h1 (b j i)
        rw [show -((n+1:ℕ):ℤ) + 1 = k by unfold k; omega] at h2
        exact h2
      have hc := laws.product laws.index hv
      rw [zero_add] at hc
      exact (B k).add_mem hc hc
    intro i j
    obtain ⟨D,hu,ht,hb⟩ := partialD i j
    have hd := hb _ _ v
    rw [data_derivative D i j ht hu crit] at hd
    have hy := laws.twice ((B k).neg_mem_iff.mp hd)
    have hz := (B k).add_mem hy (laws.monotone (by unfold k; omega : k ≤ 0) (data i j))
    simpa [k] using hz

theorem scaled_tangent {X : Mat m F} (sp : Sp X) (s a : F)
    (D : Derivation ℚ F F) (ds : D s = a*s) :
    ∃ H, lie H ∧ md D (s • X) = a • (s • X) + (s • X)*H := by
  obtain ⟨H,l,e⟩ := md_tangent D sp
  refine ⟨H,l,?_⟩
  rw [Matrix.smul_mul, ← e]
  ext i j
  simp only [md, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Derivation.leibniz,
    ds, Matrix.add_apply]
  ring

theorem scaled_no_pole {B : ℤ → AddSubgroup F} {E : Derivation ℚ F F} {e s : F}
    (laws : OrderLaws B E e) (es : E s = e*s) {X U : Mat m F} (sp : Sp X)
    (data : entries (B 0) U)
    (crit : ∀ H, lie H → pairing (s • X-U) ((s • X)*H) = 0)
    (radial : ∃ A, lie A ∧ entries (B 1) (s • X-(s • X)*A))
    (cu : md E U = 0)
    (partialD : ∀ i j, ∃ D : Derivation ℚ F F, md D U = single i j 1 ∧
      D s = 0 ∧ ∀ k x, x ∈ B k → D x ∈ B k)
    (finite : ∃ n : ℕ, entries (B (-(n:ℤ))) (s • X)) :
    entries (B 0) (s • X) := by
  refine no_pole laws data crit radial (scaled_tangent sp s e E es) cu ?_ finite
  intro i j
  obtain ⟨D,h,ds,b⟩ := partialD i j
  refine ⟨D,h,?_,b⟩
  simpa using scaled_tangent sp s 0 D (by rw [ds, zero_mul])
end SP03
