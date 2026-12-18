module
public import TR03.Reduction
public import TR03.Exchange
@[expose] public section
noncomputable section
namespace TR03
open Finset Matrix
variable {n k m : ℕ} {v : Fin n → ℝ} {z : ℝ}

def turn (Q : Sq (Fin n)) (i j : Fin n) (t : ℝ) : Sq (Fin n) :=
  Matrix.of fun r c =>
    if c = i then √(1-t)*Q r i + √t*Q r j
    else if c = j then √(1-t)*Q r j - √t*Q r i else Q r c

theorem turnOrth (Q : Sq (Fin n)) (h : Q*Qᵀ = 1)
    {i j : Fin n} (ne : i ≠ j) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    turn Q i j t * (turn Q i j t)ᵀ = 1 := by
  rw [← h]
  ext r l
  simp only [Matrix.mul_apply,transpose_apply]
  have ji : j ∈ univ.erase i := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ ji]
  conv_rhs => rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ ji]
  rw [← add_assoc,← add_assoc]
  congr 1
  · simp only [turn,of_apply,ite_true,ite_eq_right ne.symm]
    linear_combination (Q r i*Q l i+Q r j*Q l j) *
      (Real.sq_sqrt (sub_nonneg.mpr ht.2)) +
      (Q r i*Q l i+Q r j*Q l j) * (Real.sq_sqrt ht.1)
  apply sum_congr rfl
  intro c hc
  simp [turn,(mem_erase.mp hc).1,(mem_erase.mp (mem_erase.mp hc).2).1]

theorem gdiag (v : Fin n → ℝ) (Q : Sq (Fin n)) (i : Fin n) :
    gram v Q i i = ∑ r, Q r i * v r * Q r i := by
  simp [gram,Matrix.mul_apply,diagonal_apply]

theorem constantDiagonal (hz : ∑ i, v i = (n:ℝ)*z) :
    ∃ Q : Sq (Fin n), Q*Qᵀ = 1 ∧ ∀ i, gram v Q i i = z := by
  classical
  let bad := fun Q : Sq (Fin n) => univ.filter fun i => gram v Q i i ≠ z
  have init : ∃ b : ℕ, ∃ Q : Sq (Fin n), Q*Qᵀ = 1 ∧ (bad Q).card = b :=
    ⟨_,1,by simp,rfl⟩
  obtain ⟨Q,hq,eq⟩ := Nat.find_spec init
  refine ⟨Q,hq,?_⟩
  have e : ∑ i, gram v Q i i = ∑ _i : Fin n, z := by
    change trace (Qᵀ * diagonal v * Q) = _
    rw [trace_mul_cycle,hq,Matrix.one_mul,trace_diagonal,hz]
    simp
  by_cases good : ∀ i, gram v Q i i ≤ z
  · intro i
    exact (good i).eq_or_lt.resolve_right fun h =>
      (sum_lt_sum (fun i _ => good i) ⟨i,mem_univ _,h⟩).ne e
  push Not at good
  obtain ⟨j,hj⟩ := good
  obtain ⟨i,hi⟩ : ∃ i, gram v Q i i < z := by
    by_contra! h
    exact (sum_lt_sum (fun i _ => h i) ⟨j,mem_univ _,hj⟩).ne e.symm
  have ne : i ≠ j := by intro l; subst j; linarith
  let f := fun t => gram v (turn Q i j t) i i
  have cont : Continuous f := by
    simp only [f,gdiag,turn,of_apply,ite_true]
    fun_prop
  have e₀ : f 0 = gram v Q i i := by simp [f,gdiag,turn]
  have e₁ : f 1 = gram v Q j j := by simp [f,gdiag,turn]
  obtain ⟨t,ht,et⟩ := intermediate_value_Icc zero_le_one cont.continuousOn
    (show z ∈ Set.Icc (f 0) (f 1) from ⟨e₀.trans_le hi.le,hj.le.trans e₁.symm.le⟩)
  let W := turn Q i j t
  have sub : bad W ⊆ bad Q := by
    intro c hc
    have a := (mem_filter.mp hc).2
    by_cases ci : c = i
    · exact (a (ci.symm ▸ et)).elim
    by_cases cj : c = j
    · subst c
      exact mem_filter.mpr ⟨mem_univ _,hj.ne'⟩
    have g : gram v W c c = gram v Q c c := by simp [gdiag,W,turn,ci,cj]
    exact mem_filter.mpr ⟨mem_univ _,g ▸ a⟩
  have ss := (ssubset_iff_of_subset sub).mpr
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi.ne⟩,fun hw => (mem_filter.mp hw).2 et⟩
  exact (Nat.find_min init (eq ▸ card_lt_card ss : (bad W).card < Nat.find init)
    ⟨W,turnOrth Q hq ne ht,rfl⟩).elim

end TR03
