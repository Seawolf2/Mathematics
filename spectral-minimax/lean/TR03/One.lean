module
public import TR03.Finite
@[expose] public section
noncomputable section
namespace TR03
open Finset Matrix
variable {v : ℕ → ℝ} {n m : ℕ}

theorem twoES (v : ℕ → ℝ) (n : ℕ) :
    2*es v (range n) 2 = (∑ i ∈ range n, v i)^2 - ∑ i ∈ range n, (v i)^2 := by
  have e := totalUp (range n) 1 (fun I => ∏ i ∈ I, v i)
  norm_num only [Nat.cast_one,one_add_one_eq_two] at e
  unfold es
  rw [← e,powersetCard_one,sum_map,pow_two,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  change (∑ j ∈ range n \ ({i} : Finset ℕ), ∏ l ∈ insert j {i}, v l) = _
  rw [sdiff_singleton_eq_erase,← add_sum_erase _ v hi]
  rw [mul_comm (v i),show (v i + ∑ j ∈ (range n).erase i, v j)*v i-(v i)^2 =
      (∑ j ∈ (range n).erase i, v j)*v i by ring,sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [prod_insert (by simpa using (mem_erase.mp hj).1 : j ∉ ({i} : Finset ℕ)),prod_singleton]

theorem oneBenchmark (hv : ∀ i, 0 < v i) (m : ℕ) :
    ∑ i, (pre v (1+m) i ^2 - ((∑ j, pre v (1+m) j)-Y 1 m v)*pre v (1+m) i) =
      ((1+m:ℕ):ℝ)*0 := by
  have p : 0 < ∑ i ∈ range (1+m), v i :=
    sum_pos (fun j _ => hv j) (nonempty_range_iff.mpr (by omega))
  have e : es v (range (1+m)) 1 = ∑ i ∈ range (1+m), v i := by
    simp [es,powersetCard_one]
  have b : Y 1 m v * (∑ i ∈ range (1+m), v i) =
      (∑ i ∈ range (1+m), v i)^2 - ∑ i ∈ range (1+m), v i ^2 := by
    rw [Y,e,div_mul_cancel₀ _ p.ne',Nat.cast_one,one_add_one_eq_two]
    exact twoES v (1+m)
  rw [sum_sub_distrib,← mul_sum]
  unfold pre
  rw [Fin.sum_univ_eq_sum_range (fun i => (v i)^2),Fin.sum_univ_eq_sum_range v]
  linarith

theorem gramSquare {u : Fin n → ℝ} {Q : Sq (Fin n)} (ho : Q*Qᵀ = 1) :
    gram u Q * gram u Q = gram (fun i => u i^2) Q := by
  rw [gram,gram,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Q,ho,
    Matrix.mul_one,Matrix.mul_assoc Qᵀ,diagonal_mul_diagonal]
  simp [pow_two]

theorem oneWitness (hv : ∀ i, 0 < v i) (m : ℕ) :
    ∃ Q : Sq (Fin (1+m)), Q*Qᵀ = 1 ∧ ∀ e : Indexing 1 m,
        loss (gram (pre v (1+m)) Q) e = Y 1 m v := by
  let u := pre v (1+m)
  let b := (∑ j, u j) - Y 1 m v
  obtain ⟨Q,ho,h⟩ := constantDiagonal (v := fun i => u i^2-b*u i) (oneBenchmark hv m)
  let K := gram u Q
  have rel (i) : (K*K) i i = b*K i i := by
    unfold K
    rw [gramSquare ho,gdiag,gdiag,mul_sum]
    have eq := h i
    rw [gdiag] at eq
    rw [← sub_eq_zero,← sum_sub_distrib,← eq]
    apply sum_congr rfl
    intro j _
    ring
  refine ⟨Q,ho,?_⟩
  intro e
  let A := K.submatrix (sel e) (sel e)
  have ha : IsUnit A.det := (isUnit_iff_isUnit_det _).mp
    ((gpd (μ := u) (fun i => hv _) ho).submatrix (injS e)).isUnit
  have prod : K.submatrix (sel e) id * K.submatrix id (sel e) = b • A := by
    rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    ext i j
    rw [Subsingleton.elim j i]
    exact rel _
  have tr : trace K = ∑ j, u j := by
    unfold K gram
    rw [trace_mul_cycle,ho,Matrix.one_mul,trace_diagonal]
  change loss K e = _
  rw [loss,trace_sub,nys,trace_mul_cycle,prod,tr]
  change _ - trace ((b • A)*A⁻¹) = _
  rw [Matrix.smul_mul,Matrix.mul_nonsing_inv A ha,trace_smul,trace_one]
  simp [b]

theorem oneColumn (mp : 0 < m) : R 1 m = 1 := by
  refine le_antisymm ((bounded mp 1).1.2 ?_) (bounded mp 1).2.1
  rintro x ⟨v,hv,rfl⟩
  obtain ⟨Q,ho,h⟩ := oneWitness hv m
  rw [div_le_iff₀ (xpos 1 mp hv),one_mul]
  apply le_trans _ ((maximumX (v := pre v (1+m)) (fun i => hv _)).2 ⟨Q,ho,rfl⟩)
  exact le_inf' (exists_index 1 m) _ fun i _ => (h i).ge

end TR03
