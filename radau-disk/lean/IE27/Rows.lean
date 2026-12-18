module
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! Sign rigidity of the mixed interpolation problem behind Crout elimination. -/
@[expose] public section
namespace IE27
open Polynomial Finset
noncomputable section
variable {q : ℕ} {x : Fin q → ℝ} {i j : Fin q}

def weightDen (x : Fin q → ℝ) (i : Fin q) : ℝ :=
  ∏ k ∈ univ.erase i, (x i - x k)

theorem weight_ne (hx : StrictMono x) (i : Fin q) : weightDen x i ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ h =>
    sub_ne_zero.mpr (hx.injective.ne (mem_erase.mp h).1.symm)

private theorem zeros (hx : StrictMono x) (ij : i < j) (H : ℝ[X])
    (left : ∀ k < i, (derivative H).eval (x k) = 0)
    (right : ∀ k > i, H.eval (x k) = 0) :
    ∃ z : Fin q → ℝ, StrictMono z ∧ z i = x i ∧ z j = x j ∧
      ∀ k, k ≠ i → k ≠ j → (derivative H).eval (z k) = 0 := by
  have ex : ∀ k : Fin q, ∃ t : ℝ, (k ≤ i ∨ k = j → t = x k) ∧
      (i < k → k < j → x k < t ∧ ∀ l, k < l → t < x l) ∧
      (j < k → t < x k ∧ ∀ l, l < k → x l < t) ∧
      (k ≠ i → k ≠ j → (derivative H).eval t = 0) := by
    intro k
    by_cases h : k ≤ i ∨ k = j
    · exact ⟨x k, fun _ => rfl, by intro _ _; omega, by intro; omega,
        fun _ _ => left k (by omega)⟩
    have aux (a b : Fin q) (ha : i < a) (hab : a < b) :
        ∃ t ∈ Set.Ioo (x a) (x b), (derivative H).eval t = 0 := by
      obtain ⟨t,ht,e⟩ := exists_deriv_eq_zero (hx hab) (f := fun t => H.eval t) (fun t _ => (H.hasDerivAt t).continuousAt.continuousWithinAt)
        ((right a ha).trans (right b (ha.trans hab)).symm)
      rw [(H.hasDerivAt t).deriv] at e
      exact ⟨t,ht,e⟩
    by_cases b : k < j
    · let a : Fin q := ⟨k.val + 1, by omega⟩
      obtain ⟨t,ht,e⟩ := aux k a (by omega) (by simp only [Fin.lt_def, a]; omega)
      exact ⟨t, fun u => (h u).elim,
        fun _ _ => ⟨ht.1,fun l _ => ht.2.trans_le (hx.monotone (by simp only [Fin.le_def, a]; omega))⟩,
        by intro; omega, fun _ _ => e⟩
    · let a : Fin q := ⟨k.val - 1, by omega⟩
      obtain ⟨t,ht,e⟩ := aux a k (by simp only [Fin.lt_def, a]; omega) (by simp only [Fin.lt_def, a]; omega)
      exact ⟨t, fun u => (h u).elim, by intro _ _; omega,
        fun _ => ⟨ht.2,fun l _ => (hx.monotone (by simp only [Fin.le_def, a]; omega)).trans_lt ht.1⟩,
        fun _ _ => e⟩
  choose z h using ex
  refine ⟨z, ?_, (h i).1 (Or.inl le_rfl), (h j).1 (Or.inr rfl), fun k => (h k).2.2.2⟩
  intro a b ab
  by_cases t : j < b
  · have xb := ((h b).2.2.1 t).2
    by_cases u : a ≤ i ∨ a = j
    · rw [(h a).1 u]; exact xb a ab
    by_cases v : j < a
    · exact ((h a).2.2.1 v).1.trans (xb a ab)
    exact (((h a).2.1 (by omega) (by omega)).2 j (by omega)).trans (xb j t)
  have xb : x b ≤ z b := by
    by_cases u : b ≤ i ∨ b = j
    · exact ((h b).1 u).symm.le
    exact ((h b).2.1 (by omega) (by omega)).1.le
  apply lt_of_lt_of_le _ xb
  by_cases u : a ≤ i
  · rw [(h a).1 (Or.inl u)]; exact hx ab
  exact ((h a).2.1 (by omega) (by omega)).2 b ab

/-- At any pivot and later node the derivative divided by its barycentric
denominator has opposite signs. No hypothesis about node spacings is needed. -/
theorem rowSign (hx : StrictMono x) (ij : i < j) (H : ℝ[X])
    (deg : H.natDegree < q)
    (left : ∀ k < i, (derivative H).eval (x k) = 0)
    (right : ∀ k > i, H.eval (x k) = 0)
    (diag : (derivative H).eval (x i) = -weightDen x i) :
    0 < (derivative H).eval (x j) / weightDen x j := by
  obtain ⟨z,hz,zi,zj,h⟩ := zeros hx ij H left right
  let s := (univ.erase i).erase j
  have cs : s.card = q - 2 := by
    unfold s
    rw [card_erase_of_mem (by simp [ij.ne']),card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]; omega
  let F : ℝ[X] := ∏ k ∈ s, (X - C (z k))
  have ev (t : ℝ) : F.eval t = ∏ k ∈ s, (t - z k) := by
    simp [F,eval_prod]
  have nz : F.eval (x i) ≠ 0 := by
    rw [ev, ← zi]
    exact prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr
      (hz.injective.ne (mem_erase.mp (mem_erase.mp hk).2).1.symm)
  let a := -weightDen x i / F.eval (x i)
  have E : derivative H = C a * F := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun k : ↥(univ.erase j) => z k.val) (hz.injective.comp Subtype.val_injective)
    · rintro ⟨k,hk⟩
      change (derivative H).eval (z k) = eval (z k) _
      by_cases ki : k = i
      · subst k; rw [zi,diag,eval_mul,eval_C, div_mul_cancel₀ _ nz]
      have kj := (mem_erase.mp hk).1
      rw [h k ki kj,eval_mul,ev,prod_eq_zero (i := k) (by simp [s,ki,kj]) (sub_self _),mul_zero]
    · simp only [Fintype.card_coe,card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin]
      have d : F.natDegree ≤ q - 2 := by
        refine (natDegree_prod_le _ _).trans ?_
        simp [cs]
      have := natDegree_derivative_le H
      have := natDegree_C_mul_le a F
      omega
  have sign (l : Fin q) (hl : l = i ∨ l = j) :
      0 < F.eval (x l) * ∏ k ∈ s, (x l - x k) := by
    rw [ev,← prod_mul_distrib]
    apply prod_pos
    intro k hk
    have ne : l ≠ k := by simp [s] at hk; omega
    have zl : z l = x l := by rcases hl with rfl|rfl <;> assumption
    rcases ne.lt_or_gt with lt|lt
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (zl ▸ hz lt)) (sub_neg.mpr (hx lt))
    · exact mul_pos (sub_pos.mpr (zl ▸ hz lt)) (sub_pos.mpr (hx lt))
  have hi : weightDen x i * F.eval (x i) < 0 := by
    unfold weightDen
    rw [← mul_prod_erase _ _ (show j ∈ univ.erase i by simp [ij.ne']),mul_assoc,mul_comm _ (eval _ _)]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (hx ij)) (sign i (Or.inl rfl))
  have hj : 0 < weightDen x j * F.eval (x j) := by
    unfold weightDen
    rw [← mul_prod_erase _ _ (show i ∈ univ.erase j by simp [ij.ne]),erase_right_comm,
      mul_assoc,mul_comm _ (eval _ _)]
    exact mul_pos (sub_pos.mpr (hx ij)) (sign j (Or.inr rfl))
  have ap : 0 < a := by
    unfold a
    rw [div_pos_iff]
    rcases mul_neg_iff.mp hi with h|h <;> simp only [neg_pos,neg_neg_iff_pos] <;> tauto
  rw [E,eval_mul,eval_C,mul_div_assoc]
  apply mul_pos ap
  rw [div_pos_iff]
  rcases mul_pos_iff.mp hj with h|h <;> tauto

end
end IE27
