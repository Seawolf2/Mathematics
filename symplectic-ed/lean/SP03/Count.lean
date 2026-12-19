module
public import SP03.Equations
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Int.ModEq

/-! Rank four arithmetic. The geometric evaluation of the four bundle
integrals is external to this file. -/
@[expose] public section
namespace SP03

theorem generic_unique {m a b : ℕ} (ha : GenericCount m a) (hb : GenericCount m b) :
    a = b := by
  obtain ⟨p,⟨u,hu⟩,hp⟩ := ha
  obtain ⟨q,⟨v,hv⟩,hq⟩ := hb
  have pn : p ≠ 0 := by rintro rfl; simp at hu
  have qn : q ≠ 0 := by rintro rfl; simp at hv
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  have claim : ∃ f : Idx m × Idx m → ℂ, MvPolynomial.eval f (p*q) ≠ 0 := by
    by_contra! hr
    exact mul_ne_zero pn qn (MvPolynomial.funext fun x => by simp [hr x])
  obtain ⟨f,hf⟩ := claim
  rw [map_mul, mul_ne_zero_iff] at hf
  let X : ComplexMat m := Matrix.of fun i j => f (i,j)
  obtain ⟨A⟩ := hp X hf.1
  obtain ⟨B⟩ := hq X hf.2
  simpa using Fintype.card_congr (A.symm.trans B)

/-- Closed-form inversion of the rank-four extension multiplicities.
The b's are the four bundle Euler integrals, the c's the open rank strata. -/
theorem invert_four (b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ : ℤ)
    (h₁ : b₁ = c₁)
    (h₂ : b₂ = 36*c₁ + c₂)
    (h₃ : b₃ = 144*c₁ + 16*c₂ + c₃)
    (h₄ : b₄ = 64*c₁ + 16*c₂ + 4*c₃ + c₄) :
    c₄ = b₄ - 4*b₃ + 48*b₂ - 1216*b₁ := by omega

/-- Residues of the four separate bundle integrals. -/
def BundleResidues (p : ℕ) (b₁ b₂ b₃ b₄ : ℤ) :=
  b₁ ≡ 8 [ZMOD (p:ℤ)] ∧ b₂ ≡ -280 [ZMOD (p:ℤ)] ∧
  b₃ ≡ 1056 [ZMOD (p:ℤ)] ∧ b₄ ≡ -3984 [ZMOD (p:ℤ)]

theorem degree_mod {p d : ℕ} {b₁ b₂ b₃ b₄ : ℤ}
    (h : BundleResidues p b₁ b₂ b₃ b₄)
    (e : (d:ℤ) = 16 - (b₄ - 4*b₃ + 48*b₂ - 1216*b₁)) :
    d ≡ 31392 [MOD p] := by
  obtain ⟨a,b,c,f⟩ := h
  apply Int.natCast_modEq_iff.mp
  rw [e]
  have r := (((f.sub (c.mul_left 4)).add (b.mul_left 48)).sub (a.mul_left 1216)).sub_left 16
  norm_num at r ⊢
  exact r

theorem recover_four (d : ℕ) (b₁ b₂ b₃ b₄ : ℤ)
    (bezout : d ≤ 2^64)
    (identity : (d:ℤ) = 16 - (b₄ - 4*b₃ + 48*b₂ - 1216*b₁))
    (a : BundleResidues 100000007 b₁ b₂ b₃ b₄)
    (b : BundleResidues 200000033 b₁ b₂ b₃ b₄)
    (c : BundleResidues 90000049 b₁ b₂ b₃ b₄) :
    d = 31392 := by
  have h₁ := degree_mod a identity
  have h₂ := degree_mod b identity
  have h₃ := degree_mod c identity
  have h := Nat.modEq_and_modEq_iff_modEq_lcm.mp
    ⟨Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨h₁,h₂⟩,h₃⟩
  have lcm : Nat.lcm (Nat.lcm 100000007 200000033) 90000049 =
      1800001403000251090011319 := by decide
  rw [lcm, Nat.ModEq, Nat.mod_eq_of_lt (by omega : d < 1800001403000251090011319)] at h
  exact h

def prediction (m : ℕ) := 2^(m*m)+2^(2*m-1)
theorem different : prediction 4 = 65664 ∧ prediction 4 ≠ 31392 := by decide

theorem incompatible (h : GenericCount 4 31392) :
    ¬ (∀ m, 1 ≤ m → GenericCount m (prediction m)) := by
  intro all
  exact different.2 (generic_unique (all 4 (by decide)) h)

end SP03
