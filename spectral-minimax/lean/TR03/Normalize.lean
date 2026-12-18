module
public import TR03.General
public import Mathlib.Data.Fin.Tuple.Sort
@[expose] public section
noncomputable section
namespace TR03
open Matrix Finset
variable {v : ℕ → ℝ} {n k m : ℕ}

theorem recip_es (hv : ∀ i, 0 < v i) (e : k+m = n) :
    es v (range n) k = (∏ i ∈ range n, v i)*es (fun i => (v i)⁻¹) (range n) m := by
  unfold es
  rw [mul_sum]
  refine sum_bij' (fun J _ => range n \ J) (fun J _ => range n \ J) ?_ ?_ ?_ ?_ ?_
  · intro J h
    obtain ⟨sub,c⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset sub,card_range,c]; omega⟩
  · intro J h
    obtain ⟨sub,c⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset sub,card_range,c]; omega⟩
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  · intro J h
    rw [prod_inv_distrib,← div_eq_mul_inv]
    have p : 0 < ∏ i ∈ range n \ J, v i := prod_pos fun i _ => hv i
    rw [eq_div_iff p.ne',mul_comm]
    exact prod_sdiff (mem_powersetCard.mp h).1

theorem scale_es (v : ℕ → ℝ) (n j : ℕ) (t : ℝ) :
    es (fun i => t*v i) (range n) j = t^j*es v (range n) j := by
  unfold es
  rw [mul_sum]
  apply sum_congr rfl
  intro J h
  rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp h).2]

def elem {n : ℕ} (u : Fin n → ℝ) (j : ℕ) :=
  ∑ S ∈ powersetCard j univ, ∏ i ∈ S, u i

theorem elem_pre (v : ℕ → ℝ) (n j : ℕ) :
    es v (range n) j = elem (pre v n) j := by
  have e : (range n) = univ.map (Fin.valEmbedding (n := n)) := by
    ext; simp
  unfold es elem
  rw [e,powersetCard_map,sum_map]
  apply sum_congr rfl
  intro S _
  exact prod_map S Fin.valEmbedding v

theorem elem_relabel (u : Fin n → ℝ) (e : Equiv.Perm (Fin n)) (j : ℕ) :
    elem (u ∘ e) j = elem u j := by
  unfold elem
  conv_rhs => rw [← map_univ_equiv e, powersetCard_map, sum_map]
  apply sum_congr rfl
  intro S _
  exact (prod_map S e.toEmbedding u).symm

theorem ordered_ext (hv : ∀ i, 0 < v i) (n : ℕ) (hn : 0 < n) :
    ∃ (μ : ℕ → ℝ) (e : Equiv.Perm (Fin n)), (∀ i, 0 < μ i) ∧ Antitone μ ∧
       pre μ n = pre v n ∘ e ∧ ∀ j, es μ (range n) j = es v (range n) j := by
  let e := Tuple.sortDesc (pre v n)
  let g : ℕ → Fin n := fun i => ⟨min i (n-1),by omega⟩
  let μ := pre v n ∘ e ∘ g
  have eg : pre μ n = pre v n ∘ e := by
    funext i
    have h : g i = i := Fin.ext (min_eq_left (by omega))
    simp only [pre,μ,Function.comp_apply,h]
  refine ⟨μ,e,fun _ => hv _,?_,eg,?_⟩
  · intro i j le
    have l : g i ≤ g j := min_le_min_right _ le
    exact (Tuple.antitone_sortDesc (pre v n)) l
  · intro j
    rw [elem_pre,elem_pre,eg,elem_relabel]

def level (v : ℕ → ℝ) (k m : ℕ) :=
  es v (range (k+m)) (k+1) / es v (range (k+m)) k

theorem normalize (hv : ∀ i, 0 < v i) (mp : 0 < m) (k : ℕ) :
    let t := level v k m
    let u := fun i => t*(v i)⁻¹
    0 < t ∧ es u (range (k+m)) m = es u (range (k+m)) (m-1) := by
  intro t u
  have a : 0 < es v (range (k+m)) (k+1) := es_pos hv (by simp; omega)
  have b : 0 < es v (range (k+m)) k := es_pos hv (by simp)
  refine ⟨div_pos a b,?_⟩
  let w := fun i => (v i)⁻¹
  have e : t * es w (range (k+m)) m = es w (range (k+m)) (m-1) := by
    have p : 0 < ∏ i ∈ range (k+m), v i := prod_pos fun i _ => hv i
    apply mul_left_cancel₀ p.ne'
    rw [mul_left_comm]
    change t * ((∏ i ∈ range (k+m), v i) * es (fun i => (v i)⁻¹) (range (k+m)) m) =
      (∏ i ∈ range (k+m), v i) * es (fun i => (v i)⁻¹) (range (k+m)) (m-1)
    rw [← recip_es hv (show k+m=k+m from rfl),
      ← recip_es hv (show k+1+(m-1) = k+m by omega)]
    exact div_mul_cancel₀ _ b.ne'
  unfold u
  rw [scale_es,scale_es,show t^m = t^(m-1)*t by rw [← pow_succ,Nat.sub_add_cancel mp],mul_assoc]
  exact congrArg _ e

end TR03
