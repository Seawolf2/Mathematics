module
public import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace TR03
open Finset

def es (μ : ℕ → ℝ) (s : Finset ℕ) (m : ℕ) :=
  ∑ J ∈ powersetCard m s, ∏ i ∈ J, μ i

variable {μ : ℕ → ℝ} {s : Finset ℕ} {i m n : ℕ}

theorem inn (μ : ℕ → ℝ) (hi : i ∈ s) (k : ℕ) :
    ∑ J ∈ powersetCard (k+1) s with i ∈ J, ∏ j ∈ J, μ j =
      μ i * es μ (s.erase i) k := by
  unfold es
  rw [mul_sum]
  refine sum_bij' (fun J _ => J.erase i) (fun J _ => insert i J) ?_ ?_ ?_ ?_ ?_
  · intro J h
    obtain ⟨hj,h⟩ := mem_filter.mp h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hj
    exact mem_powersetCard.mpr ⟨erase_subset_erase _ hs,by rw [card_erase_of_mem h,hc]; omega⟩
  · intro J h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
    have hn : i ∉ J := fun h => notMem_erase _ _ (hs h)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi (hs.trans (erase_subset _ _)),
       by rw [card_insert_of_notMem hn,hc]⟩,mem_insert_self _ _⟩
  · exact fun _ h => insert_erase (mem_filter.mp h).2
  · intro J h
    exact erase_insert (fun a => notMem_erase _ _ ((mem_powersetCard.mp h).1 a))
  · exact fun J h => (mul_prod_erase _ μ (mem_filter.mp h).2).symm

theorem rec_es (μ : ℕ → ℝ) (hi : i ∉ s) (k : ℕ) :
    es μ (insert i s) (k+1) = es μ s (k+1)+μ i*es μ s k := by
  have p := inn μ (mem_insert_self i s) k
  rw [erase_insert hi] at p
  have f : {J ∈ powersetCard (k+1) (insert i s) | i ∉ J} = powersetCard (k+1) s := by
    ext J
    simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨sub,hc⟩,hn⟩
      exact ⟨fun j h => (mem_insert.mp (sub h)).resolve_left (fun e => hn (e ▸ h)),hc⟩
    · rintro ⟨sub,hc⟩
      exact ⟨⟨sub.trans (subset_insert _ _),hc⟩,fun h => hi (sub h)⟩
  rw [← p,add_comm (es μ s (k+1))]
  unfold es
  rw [← f,sum_filter_add_sum_filter_not]

theorem es_nn (hp : ∀ i, 0 < μ i) (s : Finset ℕ) (k : ℕ) : 0 ≤ es μ s k :=
  sum_nonneg fun _J _ => prod_nonneg fun i _ => (hp i).le

@[simp] theorem es0 (μ : ℕ → ℝ) (s : Finset ℕ) : es μ s 0 = 1 := by simp [es]

theorem newton (hp : ∀ i, 0 < μ i) (s : Finset ℕ) (k l : ℕ) (le : l ≤ k) :
    es μ s (k+1)*es μ s l ≤ es μ s k*es μ s (l+1) := by
  induction s using Finset.induction_on generalizing k l with
  | empty =>
    have e (r : ℕ) : powersetCard (r+1) (∅ : Finset ℕ) = ∅ :=
      powersetCard_eq_empty.mpr (by simp)
    simp [es,e]
  | @insert i s hi ih =>
    rcases le.eq_or_lt with e|lt
    · rw [e,mul_comm]
    cases k with
    | zero => omega
    | succ k =>
      have a := ih (k+1) l le
      cases l with
      | zero =>
        simp only [rec_es μ hi,es0]
        simp only [es0] at a
        nlinarith only [a,mul_nonneg (sq_nonneg (μ i)) (es_nn hp s k),
          mul_le_mul_of_nonneg_left (ih k 0 (by omega)) (hp i).le, es0 μ s,
          mul_nonneg (hp i).le (mul_nonneg (es_nn hp s k) (es_nn hp s 1))]
      | succ l =>
        simp only [rec_es μ hi]
        linarith only [a,mul_le_mul_of_nonneg_left (ih (k+1) l (by omega)) (hp i).le,
          mul_le_mul_of_nonneg_left (ih k (l+1) (by omega)) (hp i).le,
          mul_le_mul_of_nonneg_left (ih k l (by omega)) (sq_nonneg (μ i))]

theorem es_pos (hp : ∀ i, 0 < μ i) (h : m ≤ s.card) : 0 < es μ s m :=
  sum_pos (fun _ _ => prod_pos fun i _ => hp i) (powersetCard_nonempty.mpr h)

theorem shrink (hp : ∀ i, 0 < μ i) (hi : i ∈ s) (hm : m < s.card)
    (hc : es μ s (m+1) ≤ es μ s m) : es μ (s.erase i) (m+1) ≤ es μ (s.erase i) m := by
  have he (j) : es μ s (j+1) = es μ (s.erase i) (j+1) + μ i * es μ (s.erase i) j := by
    simpa [insert_erase hi] using rec_es μ (notMem_erase i s) j
  apply le_of_mul_le_mul_left _ (es_pos hp hm.le)
  have h := mul_le_mul_of_nonneg_right hc (es_nn hp (s.erase i) m)
  rw [he] at h
  cases m with
  | zero =>
    simp only [es0] at *
    linarith [hp i]
  | succ m =>
    rw [he m] at h ⊢
    linarith only [h, mul_le_mul_of_nonneg_left (newton hp (s.erase i) (m+1) m (by omega)) (hp i).le]

theorem prefixes (hp : ∀ i, 0 < μ i) (hm : m ≤ n)
    (hc : es μ (range n) (m+1) ≤ es μ (range n) m) :
    ∀ l, m ≤ l → l ≤ n → es μ (range l) (m+1) ≤ es μ (range l) m := by
  induction n with
  | zero =>
    intro l _ h
    simpa [Nat.eq_zero_of_le_zero h] using hc
  | succ n ih =>
    intro l ml ln
    rcases ln.eq_or_lt with e|lt
    · simpa [e] using hc
    have h := shrink hp (mem_range.mpr (Nat.lt_succ_self n)) (by rw [card_range]; omega) hc
    apply ih (by omega) _ l ml (by omega)
    simpa [range_add_one] using h

theorem mass (hp : ∀ i, 0 < μ i) (hm : m < n)
    (hc : es μ (range n) (m+1) ≤ es μ (range n) m) :
    ∑ i ∈ range n, μ i/(1+μ i) ≤ (m:ℝ)+1 := by
  let s := range n
  have ep : 0 < es μ s (m+1) := es_pos hp (by simp [s]; omega)
  apply le_of_mul_le_mul_right _ ep
  rw [sum_mul]
  calc
    _ ≤ ∑ i ∈ s, ∑ J ∈ powersetCard (m+1) s with i ∈ J, ∏ j ∈ J, μ j := by
      apply sum_le_sum
      intro i hi
      rw [inn μ hi]
      have h := shrink hp hi (by simp [hm]) hc
      have e := rec_es μ (notMem_erase i s) m
      rw [insert_erase hi] at e
      have hi' := hp i
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 1+μ i),e]
      linarith only [mul_le_mul_of_nonneg_left h hi'.le]
    _ = _ := by
      simp only [sum_filter]
      rw [sum_comm]
      unfold es
      rw [mul_sum]
      apply sum_congr rfl
      intro J hj
      obtain ⟨sub,card⟩ := mem_powersetCard.mp hj
      rw [← sum_filter,show s.filter (· ∈ J) = J by ext; simp; exact fun h => sub h]
      simp [card]

end TR03
