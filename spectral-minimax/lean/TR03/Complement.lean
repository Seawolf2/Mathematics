module
public import TR03.Spread
public import TR03.Cut
@[expose] public section
noncomputable section
namespace TR03
open Matrix Finset
variable {m n j : ℕ} {μ : ℕ → ℝ} {z : ℝ}

theorem diagonal_test {A : Sq (Fin m)} (ha : A.PosDef) (hz : 0 < z)
    (i : Fin m) (h : A i i ≤ z) : 1 ≤ z*A⁻¹ i i := by
  have e := complete ha (Pi.single i 1) i z
  simp [energy] at e
  apply le_of_mul_le_mul_left _ hz
  linarith

theorem block_bound {u : Fin j → ℝ} {v : Fin n → ℝ} (pu : ∀ i, 0 < u i)
    (pv : ∀ i, 0 < v i) (hz : 0 < z) (jm : j < m) (hs : spread v z) :
    hard m (Sum.elim u v) (z/((m:ℝ)-j)) := by
  classical
  obtain ⟨V,ho,hw⟩ := hs
  have hq := direct_ortho (show (1:Sq (Fin j)) * (1:Sq (Fin j))ᵀ = 1 by simp) ho
  refine ⟨_,hq,?_⟩
  intro f hf
  let X := gram (Sum.elim u v) (direct 1 V)
  let A := X.submatrix f f
  have ha : A.PosDef := (gpd (μ := Sum.elim u v)
    (by rintro (i|i); exact pu i; exact pv i) hq).submatrix hf
  let first := (univ : Finset (Fin j)).image (Sum.inl : Fin j → Fin j ⊕ Fin n)
  let J := univ.filter (fun i => f i ∈ first)
  have count : J.card ≤ j := by
    have h : J.image f ⊆ first := by
      intro a he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hi).2
    have e := (card_le_card h).trans (card_image_le (f := Sum.inl) (s := univ))
    simpa only [card_image_of_injective J hf,card_univ,Fintype.card_fin] using e
  have e : ∑ _ : Fin m, (1:ℝ) ≤ ∑ i : Fin m, (z*A⁻¹ i i + if f i ∈ first then 1 else 0) := by
    apply sum_le_sum
    intro i _
    by_cases c : f i ∈ first
    · rw [ite_eq_left c]
      linarith [mul_pos hz (ha.inv.diag_pos (i := i))]
    rw [ite_eq_right c,add_zero]
    apply diagonal_test ha hz
    change X (f i) (f i) ≤ z
    unfold X
    rw [direct_gram]
    cases h : f i with
    | inl a => exact (c (by simp [first,h])).elim
    | inr a => exact hw a
  rw [sum_add_distrib,← mul_sum,← sum_filter] at e
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at e
  change (m:ℝ) ≤ z * trace A⁻¹ + J.card at e
  have mp : (0:ℝ) < m-j := by exact sub_pos.mpr (by exact_mod_cast jm)
  change 1 ≤ z/((m:ℝ)-j) * trace A⁻¹
  rw [div_mul_eq_mul_div,le_div_iff₀ mp]
  linarith only [e,show (J.card:ℝ) ≤ j by exact_mod_cast count]

theorem hasBound.mono {C D : ℝ} (h : hasBound μ m n C) (e : C ≤ D) :
    hasBound μ m n D := by
  obtain ⟨z,a,b,c⟩ := h
  exact ⟨z,a,b,c.trans e⟩

theorem harmonic (hp : ∀ i, 0 < μ i) (hm : Antitone μ) (mn : 4*m ≤ n)
    (jm : j < m) (h : ∑ i ∈ Ico j n, μ i ≤ 4*√(m:ℝ)*((m:ℝ)-j)) :
    hasBound μ m n (16*√(m:ℝ)) := by
  let z := 2*(∑ i ∈ Ico j n, μ i)/(((n-j:ℕ):ℝ)+1)
  have jp : (j:ℝ) < m := by exact_mod_cast jm
  have d : 0 < (m:ℝ)-j := sub_pos.mpr jp
  have zp : 0 < z := by
    have : 0 < ∑ i ∈ Ico j n, μ i := sum_pos (fun i _ => hp i) (nonempty_Ico.mpr (by omega))
    unfold z; positivity
  refine ⟨z/((m:ℝ)-j),(div_pos zp d).le,?_,?_⟩
  · have H : hard m (pre μ (j+(n-j))) (z/((m:ℝ)-j)) := by
      apply transport finSumFinEquiv
      rw [cat]
      apply block_bound (fun i => hp _) (fun i => hp _) zp jm
      unfold z
      rw [sum_Ico_eq_sum_range]
      exact distribute (n-j) (fun i => μ (j+i)) (fun i => hp _)
        (fun i k le => hm (by omega))
    exact Eq.mp (congrArg (fun p => hard m (pre μ p) (z/((m:ℝ)-j)))
      (show j+(n-j)=n by omega)) H
  · have e : (n:ℝ)+1 ≤ 2*(((n-j:ℕ):ℝ)+1) := by
      exact_mod_cast (by omega : n+1 ≤ 2*(n-j+1))
    have zz : z*(((n-j:ℕ):ℝ)+1) = 2*(∑ i ∈ Ico j n, μ i) :=
      div_mul_cancel₀ _ (by positivity)
    rw [← mul_div_assoc,div_le_iff₀ d]
    linarith only [mul_le_mul_of_nonneg_right e zp.le,zz,h]

/-- A balanced-case estimate implies the complementary bound for arbitrary length.
The precision eigenvalues are decreasing and the elementary ratio is normalized. -/
theorem complement {C : ℝ} (c : 0 ≤ C) (hp : ∀ i, 0 < μ i) (hm : Antitone μ)
    (mp : 0 < m) (mn : 4*m ≤ n)
    (norm : es μ (range n) m ≤ es μ (range n) (m-1))
    (balanced : ∀ N, 4*m ≤ N → N < 8*m → N ≤ n →
       es μ (range N) m ≤ es μ (range N) (m-1) → hasBound μ m N (C*√(m:ℝ))) :
    hasBound μ m n ((C+24)*√(m:ℝ)) := by
  have e : m-1+1 = m := by omega
  have norm' : es μ (range n) (m-1+1) ≤ es μ (range n) (m-1) := by rw [e]; exact norm
  have marg := mass hp (by omega : m-1 < n) norm'
  rw [Nat.cast_sub mp,Nat.cast_one,sub_add_cancel] at marg
  rcases dichotomy hp hm mp mn marg with tail|⟨j,jm,h⟩
  · have b (N) (a : 4*m ≤ N) (d : N < 8*m) (l : N ≤ n) : hasBound μ m N (C*√(m:ℝ)) := by
      apply balanced N a d l
      simpa only [e] using prefixes hp (by omega) norm' N (by omega) l
    exact (dyadic hp hm mp mn b).mono (by linarith)
  · exact (harmonic hp hm mn jm h).mono (by nlinarith [Real.sqrt_nonneg (m:ℝ)])

end TR03
