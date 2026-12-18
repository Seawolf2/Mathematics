module
public import IE27.Rows
public import Mathlib.Data.Matrix.Mul

@[expose] public section
namespace IE27
open Polynomial Finset Matrix
noncomputable section
variable {q : ℕ} {x : Fin q → ℝ}

def basisNum (x : Fin q → ℝ) (k : Fin q) : ℝ[X] :=
  ∏ l ∈ univ.erase k, (X - C (x l))

theorem basisDegree (x : Fin q → ℝ) (k : Fin q) :
    (basisNum x k).natDegree = q-1 := by
  unfold basisNum
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

theorem basisValue (x : Fin q → ℝ) (k l : Fin q) :
    (basisNum x k).eval (x l) = if k = l then weightDen x l else 0 := by
  simp only [basisNum,eval_prod,eval_sub,eval_X,eval_C]
  split
  · subst k; rfl
  · exact prod_eq_zero (i := l) (by simp_all [ne_comm]) (sub_self _)

/-- Negative transposed differentiation in the unnormalized cardinal basis.
Only the entries above the final row are used in the elimination theorem. -/
def dual (x : Fin q → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  fun k l => -((derivative (basisNum x k)).eval (x l)) / weightDen x l

theorem derivativeSum (hx : StrictMono x) (H : ℝ[X]) (deg : H.natDegree < q)
    (i : Fin q) (hi : i.val + 1 < q) :
    ∑ j, (derivative H).eval (x j) / weightDen x j = 0 := by
  let a := fun j => (derivative H).eval (x j) / weightDen x j
  have eqn : derivative H = ∑ j, C (a j) * basisNum x j := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ hx.injective
    · intro j
      rw [eval_finsetSum,sum_eq_single j]
      · rw [eval_mul,eval_C,basisValue,ite_eq_left rfl]
        exact (div_mul_cancel₀ _ (weight_ne hx j)).symm
      · intro k _ ne; rw [eval_mul,basisValue,ite_eq_right ne,mul_zero]
      · simp
    · rw [Fintype.card_fin]
      exact max_lt (by have := natDegree_derivative_le H; omega) (lt_of_le_of_lt
        (natDegree_sum_le_of_forall_le _ _ (fun k _ =>
          (natDegree_C_mul_le _ _).trans (basisDegree x k).le)) (by omega))
  have c := congrArg (fun p : ℝ[X] => p.coeff (q-1)) eqn
  have m (j : Fin q) : (basisNum x j).coeff (q-1) = 1 := by
    rw [← basisDegree x j,coeff_natDegree]
    exact monic_prod_X_sub_C _ _
  have d : (derivative H).natDegree < q-1 := by
    have := natDegree_derivative_le H; omega
  simp only [coeff_eq_zero_of_natDegree_lt d,finsetSum_coeff,coeff_C_mul,m,mul_one] at c
  exact c.symm

/-- Any lower elimination of the dual differentiation matrix with unit
upper pivots yields strictly negative upper entries and zero nonfinal row sums. -/
theorem stochasticRows (hx : StrictMono x) (B U : Matrix (Fin q) (Fin q) ℝ)
    (low : ∀ i k, i < k → B i k = 0)
    (up : ∀ i k, k < i → U i k = 0) (one : ∀ i, U i i = 1)
    (fac : ∀ i, i.val + 1 < q → ∀ k, (B * dual x) i k = U i k)
    (i : Fin q) (hi : i.val + 1 < q) :
    (∀ j > i, U i j < 0) ∧ (∑ j, U i j) = 0 := by
  let H := ∑ k, C (B i k) * basisNum x k
  have deg : H.natDegree < q := lt_of_le_of_lt
    (natDegree_sum_le_of_forall_le _ _ (fun k _ =>
      (natDegree_C_mul_le _ _).trans (basisDegree x k).le)) (by omega)
  have value (j : Fin q) : (derivative H).eval (x j) / weightDen x j = -U i j := by
    rw [← fac i hi j,Matrix.mul_apply,← sum_neg_distrib]
    unfold H
    rw [derivative_sum,eval_finsetSum,div_eq_mul_inv, Finset.sum_mul]
    apply sum_congr rfl
    intro k _
    rw [derivative_C_mul,eval_mul,eval_C]
    unfold dual
    ring
  have left : ∀ k < i, (derivative H).eval (x k) = 0 := by
    intro k h
    have v := (div_eq_iff (weight_ne hx k)).mp (value k)
    simpa [up i k h] using v
  have right : ∀ k > i, H.eval (x k) = 0 := by
    intro k h
    unfold H
    rw [eval_finsetSum]
    apply sum_eq_zero
    intro l _
    rw [eval_mul,eval_C,basisValue]
    split
    · subst l; rw [low i k h,zero_mul]
    · rw [mul_zero]
  have pivot : (derivative H).eval (x i) = -weightDen x i := by
    simpa [one] using (div_eq_iff (weight_ne hx i)).mp (value i)
  constructor
  · intro j ij
    have p := rowSign hx ij H deg left right pivot
    rwa [value,neg_pos] at p
  · have p := derivativeSum hx H deg i hi
    simp only [value,sum_neg_distrib,neg_eq_zero] at p
    exact p

end
end IE27
