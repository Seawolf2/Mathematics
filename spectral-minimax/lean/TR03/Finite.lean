module
public import TR03.Diagonal
@[expose] public section
noncomputable section
namespace TR03
open Finset Matrix
variable {μ v : ℕ → ℝ} {k m n : ℕ}

theorem harmonic_sum (hp : ∀ i, 0 < μ i) (hm : Antitone μ) (lt : m < n)
    (eq : es μ (range n) (m+1) = es μ (range n) m) :
    ∑ i ∈ Ico m n, μ i ≤ (m:ℝ)+1 := by
  have g (T : Finset ℕ) (ht : T ∈ powersetCard m (range n)) :
      ∑ i ∈ Ico m n, μ i ≤ ∑ i ∈ range n \ T, μ i := by
    have h := (mem_powersetCard.mp ht).2
    have c : (T \ range m).card = (range m \ T).card := by
      have e := card_sdiff_add_card_inter T (range m)
      rw [inter_comm,h] at e
      have f := card_sdiff_add_card_inter (range m) T
      rw [card_range] at f
      omega
    have a := sum_le_sum (s := T \ range m) (g := fun _ => μ m)
      (fun j h => hm (not_lt.mp (fun e => (mem_sdiff.mp h).2 (mem_range.mpr e))))
    have b := sum_le_sum (s := range m \ T) (f := fun _ => μ m)
      (fun j h => hm (mem_range.mp (mem_sdiff.mp h).1).le)
    rw [sum_const,c,← sum_const] at a
    have d := sub_nonpos.mpr (a.trans b)
    rw [sum_sdiff_sub_sum_sdiff] at d
    linarith [sum_sdiff (f := μ) (mem_powersetCard.mp ht).1,sum_range_add_sum_Ico μ lt.le]
  have e := totalUp (range n) m (fun I => ∏ i ∈ I, μ i)
  change _ = ((m:ℝ)+1)*es μ (range n) (m+1) at e
  rw [eq] at e
  apply le_of_mul_le_mul_right _ (es_pos hp (show m ≤ (range n).card by simp; omega))
  rw [← e]
  unfold es
  rw [mul_sum]
  apply sum_le_sum
  intro T ht
  apply le_trans (mul_le_mul_of_nonneg_right (g T ht) (prod_nonneg fun j _ => (hp j).le))
  rw [sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  exact (prod_insert (mem_sdiff.mp hi).2).symm

theorem harmonic_all (mp : 0 < m) (hv : ∀ i, 0 < v i) (k : ℕ) :
    ∃ Q : Sq (Fin (k+m)), Q*Qᵀ = 1 ∧ ∀ e : Indexing k m,
      Y k m v ≤ m*loss (gram (pre v (k+m)) Q) e := by
  let u := fun i => level v k m*(v i)⁻¹
  obtain ⟨tp,hn⟩ := normalize hv mp k
  have upos (i) : 0 < u i := mul_pos tp (inv_pos.mpr (hv i))
  obtain ⟨μ,e,hp,hm,re,esame⟩ := ordered_ext upos (k+m) (by omega)
  let j := m-1
  have jm : j+1 = m := by unfold j; omega
  have h : es μ (range (k+m)) (j+1) = es μ (range (k+m)) j := by
    rw [jm,esame,esame]
    exact hn
  have mass := harmonic_sum hp hm (show j < k+m by omega) h
  have jr : (j:ℝ)+1 = m := by exact_mod_cast jm
  rw [jr] at mass
  let H := ∑ i ∈ Ico j (k+m), μ i
  have pos : 0 < H := sum_pos (fun i _ => hp i) (nonempty_Ico.mpr (by omega))
  let z := H/((k:ℝ)+1)
  have zp : 0 < z := by unfold z; positivity
  apply actual_cost mp hv (z := z) _ (by
    rw [show ((k:ℝ)+1)*z = H from mul_div_cancel₀ H (by positivity)]
    exact mass)
  apply transport e
  rw [← re]
  have old : hard m (pre μ (j+(k+1))) z := by
    apply transport finSumFinEquiv
    rw [cat]
    have data : spread (fun i : Fin (k+1) => μ (j+i.val)) z := by
      have sum : ∑ i : Fin (k+1), μ (j+i.val) = ((k+1:ℕ):ℝ)*z := by
        rw [Fin.sum_univ_eq_sum_range (fun i => μ (j+i)),Nat.cast_add,Nat.cast_one]
        unfold z H
        rw [mul_div_cancel₀ _ (by positivity),sum_Ico_eq_sum_range,show k+m-j = k+1 by omega]
      obtain ⟨Q,o,p⟩ := constantDiagonal (v := fun i : Fin (k+1) => μ (j+i.val)) sum
      exact ⟨Q,o,fun i => (p i).le⟩
    have goal := block_bound (u := pre μ j) (fun i => hp _) (fun i => hp _) zp
      (show j < m by omega) data
    rw [show (m:ℝ)-j=1 by linarith,div_one] at goal
    exact goal
  exact Eq.mp (congrArg (fun p => hard m (pre μ p) z)
    (show j+(k+1)=k+m by omega)) old

def quotients (k m : ℕ) := {x | ∃ spec : ℕ → ℝ, (∀ i, 0 < spec i) ∧
  x = Y k m spec / X k m (pre spec (k+m))}

theorem ratio_le_m (mp : 0 < m) (hv : ∀ i, 0 < v i) (k : ℕ) :
    Y k m v / X k m (pre v (k+m)) ≤ m := by
  obtain ⟨Q,ho,h⟩ := harmonic_all mp hv k
  apply (div_le_iff₀ (xpos k mp hv)).mpr
  have pv (i) : 0 < pre v (k+m) i := hv _
  have le : optimum k m (gram (pre v (k+m)) Q) ≤ X k m (pre v (k+m)) :=
    (maximumX pv).2 ⟨Q,ho,rfl⟩
  obtain ⟨e,_,he⟩ := exists_mem_eq_inf' (exists_index k m) (loss (gram (pre v (k+m)) Q))
  unfold optimum at le
  rw [he] at le
  exact (h e).trans (mul_le_mul_of_nonneg_left le (by positivity))

theorem flat_ratio (mp : 0 < m) (k : ℕ) : (1:ℝ) ∈ quotients k m := by
  let v : ℕ → ℝ := fun _ => 1
  refine ⟨v,fun _ => one_pos,?_⟩
  have eq : Y k m v = m := by
    rw [Y,div_eq_iff (es_pos (μ := v) (fun _ => one_pos) (by simp)).ne']
    have c := Nat.choose_succ_right_eq (k+m) k
    rw [Nat.add_sub_cancel_left] at c
    simp [es,v,card_powersetCard]
    exact_mod_cast (by linarith only [c] :
      (k+1)*(k+m).choose (k+1) = m*(k+m).choose k)
  obtain ⟨Q,o,h⟩ := (maximumX (k := k) (m := m) (v := pre v (k+m)) (fun _ => one_pos)).1
  obtain ⟨e,_,he⟩ := exists_mem_eq_inf' (exists_index k m) (loss (gram (pre v (k+m)) Q))
  have a : gram (pre v (k+m)) Q = 1 := by
    change Qᵀ * diagonal (fun _ => (1:ℝ)) * Q = 1
    rw [diagonal_one,Matrix.mul_one,mul_eq_one_comm]
    exact o
  unfold optimum at h
  rw [eq,h,he,general_schur (gpd (μ := pre v (k+m)) (fun _ => one_pos) o),a,inv_one,submatrix_one _ (injT e),
    inv_one,trace_one,Fintype.card_fin,div_self (by positivity)]

theorem bounded (mp : 0 < m) (k : ℕ) :
    IsLUB (quotients k m) (R k m) ∧ 1 ≤ R k m ∧ R k m ≤ m := by
  have ub : (m:ℝ) ∈ upperBounds (quotients k m) := by
    rintro x ⟨v,hv,rfl⟩
    exact ratio_le_m mp hv k
  have lub : IsLUB (quotients k m) (R k m) :=
    isLUB_csSup ⟨1,flat_ratio mp k⟩ ⟨_,ub⟩
  exact ⟨lub,lub.1 (flat_ratio mp k),lub.2 ub⟩

theorem omit_one (k : ℕ) : R k 1 = 1 := by
  obtain ⟨_,l,r⟩ := bounded (by decide : 0 < 1) k
  exact le_antisymm (by simpa using r) l

end TR03
