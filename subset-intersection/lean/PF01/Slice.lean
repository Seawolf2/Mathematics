module
public import PF01.Dimension

/-! Rigidity of parallel linear evaluations on the balanced slice. -/
@[expose] public section
noncomputable section
open Finset Module
namespace PF01
abbrev Half := Slice 8 4
abbrev Pt := Fin 8
abbrev e (i : Pt) : Vec 8 := Pi.single i 1
abbrev diff (i j : Pt) := e i - e j

def opp (s : Half) : Half := ⟨s.valᶜ, by rw [card_compl, s.property]; decide⟩

theorem outside (i j a b : Pt) :
    ∃ s : Finset Pt, s.card = 2 ∧ i ∉ s ∧ j ∉ s ∧ a ∉ s ∧ b ∉ s := by
  have le : 2 ≤ ({i,j,a,b}ᶜ : Finset Pt).card := by
    rw [card_compl, Fintype.card_fin]
    have : ({i,j,a,b} : Finset Pt).card ≤ 4 := card_le_four
    omega
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq le
  exact ⟨s,hc, fun h => mem_compl.mp (hs h) (by simp), fun h => mem_compl.mp (hs h) (by simp),
    fun h => mem_compl.mp (hs h) (by simp), fun h => mem_compl.mp (hs h) (by simp)⟩

theorem corner {s : Finset Pt} {i a : Pt} (hs : s.card = 2)
    (hi : i ∉ s) (ha : a ∉ s) (hn : a ≠ i) :
    ∃ t : Half, bits t.val = e i + (e a + bits s) := by
  have h : i ∉ insert a s := by simp [hi, Ne.symm hn]
  refine ⟨⟨insert i (insert a s), by rw [card_insert_of_notMem h,card_insert_of_notMem ha,hs]⟩,?_⟩
  exact (bits_insert h).trans (congrArg (e i + ·) (bits_insert ha))

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem range_cover (L : Vec 8 →ₗ[ℝ] E) (U : Submodule ℝ E)
    (h : ∀ i, L (e i) ∈ U) : LinearMap.range L ≤ U := by
  rintro _ ⟨x,rfl⟩
  rw [← single_expand x, map_sum]
  exact U.sum_mem fun i _ => by rw [map_smul]; exact U.smul_mem _ (h i)

theorem sum_basis : ∑ i, e i = (1 : Vec 8) := by
  simpa [e] using (single_expand (1 : Vec 8))

omit [FiniteDimensional ℝ E] in
theorem range_centered (L : Vec 8 →ₗ[ℝ] E) (h1 : L 1 = 0) (T : Finset Pt)
    (ht : T.card < 8) (U : Submodule ℝ E) (inside : ∀ i ∈ T, L (e i) ∈ U)
    (rest : ∀ a ∉ T, ∀ b ∉ T, L (diff a b) ∈ U) :
    LinearMap.range L ≤ U := by
  apply range_cover
  intro a
  by_cases ha : a ∈ T
  · exact inside a ha
  have eq := sum_compl_add_sum T (fun b => L (e b))
  rw [← map_sum L e univ, sum_basis, h1] at eq
  have m : (∑ b ∈ Tᶜ, L (e b)) ∈ U := by
    rw [eq_neg_of_add_eq_zero_left eq]
    exact U.neg_mem (U.sum_mem inside)
  have h : (∑ b ∈ Tᶜ, (L (e a) - L (e b))) ∈ U := U.sum_mem fun b hb => by
    rw [← map_sub]; exact rest a ha b (mem_compl.mp hb)
  rw [sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, U.sub_mem_iff_left m] at h
  apply (U.smul_mem_iff (s := (Tᶜ.card : ℝ)) _).mp h
  rw [card_compl, Fintype.card_fin]; exact_mod_cast (show 8 - T.card ≠ 0 by omega)

omit [FiniteDimensional ℝ E] in
theorem centered_step (L : Vec 8 →ₗ[ℝ] E) (h1 : L 1 = 0)
    (rank : 4 ≤ finrank ℝ (LinearMap.range L)) (v : E) :
    ∃ i, L (diff i 0) ∉ Submodule.span ℝ {v} := by
  by_contra! h
  have le := range_centered L h1 ∅ (by decide) (Submodule.span ℝ {v}) (by simp)
    (fun a _ b _ => by
      rw [show diff a b = diff a 0 - diff b 0 by unfold diff; abel, map_sub]
      exact Submodule.sub_mem _ (h a) (h b))
  have := (Submodule.finrank_mono le).trans (dimLine v)
  omega

theorem parallel_step (F L : Vec 8 →ₗ[ℝ] E) (h1 : L 1 = 0)
    (rank : 4 ≤ finrank ℝ (LinearMap.range L))
    (par : ∀ s : Half, ∃ c : ℝ, F (bits s.val) = c • L (bits s.val)) (i j : Pt) :
    ∃ c : ℝ, F (diff i j) = c • L (diff i j) := by
  let p := diff i j
  let W := Submodule.span ℝ ({L p,F p} : Set E)
  have lp : L p ∈ W := Submodule.subset_span (by simp)
  have fp : F p ∈ W := Submodule.subset_span (by simp)
  by_contra hn
  have base (s : Finset Pt) (hs : s.card = 2) (hi : i ∉ s) (hj : j ∉ s)
      (a : Pt) (ha : a ∉ s) (ai : a ≠ i) (aj : a ≠ j) :
      L (e j + (e a + bits s)) ∈ W := by
    obtain ⟨u,hu⟩ := corner hs hi ha ai
    obtain ⟨v,hv⟩ := corner hs hj ha aj
    obtain ⟨c,hc⟩ := par u
    obtain ⟨d,hd⟩ := par v
    let x := e j + (e a + bits s)
    have ex : bits u.val = p + x := by rw [hu]; unfold x p diff; abel
    rw [ex, map_add F p x, map_add L p x] at hc
    rw [hv] at hd
    change F x = d • L x at hd
    rw [hd, smul_add] at hc
    have eq : (c-d) • L x = F p - c • L p := by
      rw [sub_smul, sub_eq_sub_iff_add_eq_add, add_comm (c • L x), ← hc]
    have ne : c-d ≠ 0 := fun h => hn ⟨c, sub_eq_zero.mp (by rw [← eq,h,zero_smul])⟩
    exact (W.smul_mem_iff ne).mp (by rw [eq]; exact W.sub_mem fp (W.smul_mem c lp))
  let U := Submodule.span ℝ {L (e i)} ⊔ W
  have wi : W ≤ U := le_sup_right
  have a : L (e i) ∈ U := Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have b : L (e j) ∈ U := (U.sub_mem_iff_right a).mp (by rw [← map_sub]; exact wi lp)
  have le : LinearMap.range L ≤ U := by
    apply range_centered L h1 {i,j} (by have : ({i,j} : Finset Pt).card ≤ 2 := card_le_two; omega)
    · intro t ht; simp at ht; rcases ht with rfl|rfl <;> assumption
    intro k hk m hm
    simp at hk hm
    obtain ⟨s,hs,hi,hj,hk',hm'⟩ := outside i j k m
    apply wi
    have z := W.sub_mem (base s hs hi hj k hk' hk.1 hk.2) (base s hs hi hj m hm' hm.1 hm.2)
    rw [← map_sub, show e j + (e k + bits s) - (e j + (e m + bits s)) = diff k m by
      unfold diff; abel] at z
    exact z
  have h := (Submodule.finrank_mono le).trans (dimInsert _ _)
  have : finrank ℝ W ≤ 2 := dimPair _ _
  omega

theorem parallel (F L : Vec 8 →ₗ[ℝ] E) (h0 : F 1 = 0) (h1 : L 1 = 0)
    (rank : 4 ≤ finrank ℝ (LinearMap.range L))
    (par : ∀ s : Half, ∃ c : ℝ, F (bits s.val) = c • L (bits s.val)) :
    ∃ c : ℝ, F = c • L := by
  have step := parallel_step F L h1 rank par
  obtain ⟨a,ha⟩ := centered_step L h1 rank 0
  have na : L (diff a 0) ≠ 0 := fun h => ha (by rw [h]; exact Submodule.zero_mem _)
  obtain ⟨c,hc⟩ := step a 0
  let G := F - c • L
  have gz : G 1 = 0 := by simp [G,h0,h1]
  have ga : G (diff a 0) = 0 := by simp [G,hc]
  have gs (i j : Pt) : ∃ d : ℝ, G (diff i j) = d • L (diff i j) := by
    obtain ⟨d,hd⟩ := step i j
    exact ⟨d-c, by simp [G,hd,sub_smul]⟩
  have rule (i j : Pt) (gi : G (diff i 0) = 0) (gj : G (diff j 0) ≠ 0) :
      L (diff i 0) ∈ Submodule.span ℝ {L (diff j 0)} := by
    obtain ⟨d,hd⟩ := gs j 0
    obtain ⟨b,hb⟩ := gs j i
    rw [show diff j i = diff j 0 - diff i 0 by unfold diff; abel, map_sub, gi, sub_zero,
      map_sub L, smul_sub] at hb
    have bn : b ≠ 0 := by intro z; rw [z,zero_smul,zero_smul,sub_zero] at hb; exact gj hb
    apply (Submodule.smul_mem_iff _ bn).mp
    have hx : b • L (diff i 0) = (b-d) • L (diff j 0) := by
      rw [sub_smul, ← hd, hb]; abel
    rw [hx]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have all (j : Pt) : G (diff j 0) = 0 := by
    by_contra gj
    obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp (rule a j ga gj)
    obtain ⟨b,hb⟩ := centered_step L h1 rank (L (diff j 0))
    apply hb
    apply rule b j _ gj
    by_contra gb
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (rule a b ga gb)
    have tn : t ≠ 0 := fun z => na (by rw [← ht,z,zero_smul])
    apply hb
    apply (Submodule.smul_mem_iff _ tn).mp
    rw [ht,← hd]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  refine ⟨c,sub_eq_zero.mp ?_⟩
  apply LinearMap.range_eq_bot.mp
  apply eq_bot_iff.mpr
  apply range_centered G gz ∅ (by decide) _ (by simp)
  intro i _ j _
  rw [show diff i j = diff i 0 - diff j 0 by unfold diff; abel, map_sub, all, all, sub_zero]
  exact Submodule.zero_mem _

end PF01
