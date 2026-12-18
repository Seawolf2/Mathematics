import TridiscBohr

/-! Additional checks for the finite arithmetic in Sections 1 and 4.
Run from the workspace root after building TridiscBohr. -/
noncomputable section
open Filter Topology
open scoped Classical
namespace Tridisc.Verification

def Q : Subfield ℝ := (Rat.castHom ℝ).fieldRange
def Gaussian (z : ℂ) := z.re ∈ Q ∧ z.im ∈ Q

theorem mem_Q (r : ℝ) : r ∈ Q ↔ ∃ q : ℚ, (q : ℝ) = r :=
  RingHom.mem_fieldRange

private lemma gz : Gaussian 0 := ⟨Q.zero_mem, Q.zero_mem⟩
private lemma go : Gaussian 1 := ⟨Q.one_mem, Q.zero_mem⟩
private lemma gr {r : ℝ} (h : r ∈ Q) : Gaussian r := ⟨h, Q.zero_mem⟩
private lemma gm {z w : ℂ} (h : Gaussian z) (g : Gaussian w) : Gaussian (z*w) :=
  ⟨Q.sub_mem (Q.mul_mem h.1 g.1) (Q.mul_mem h.2 g.2),
   Q.add_mem (Q.mul_mem h.1 g.2) (Q.mul_mem h.2 g.1)⟩
private lemma ga {z w : ℂ} (h : Gaussian z) (g : Gaussian w) : Gaussian (z+w) :=
  ⟨Q.add_mem h.1 g.1, Q.add_mem h.2 g.2⟩
private lemma gp {z : ℂ} (h : Gaussian z) (k : ℕ) : Gaussian (z^k) := by
  induction k with
  | zero => simpa using go
  | succ k ih => rw [pow_succ]; exact gm ih h

private lemma meshQ (n : ℕ) : mesh n ∈ Q :=
  Q.mul_mem (ofNat_mem Q 12) (Q.pow_mem (natCast_mem Q n) _)
private lemma errQ (n : ℕ) : err n ∈ Q := Q.div_mem Q.one_mem (natCast_mem Q n)
private lemma gridQ {n : ℕ} {z : ℂ} (h : lattice n z) : Gaussian z := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  unfold Gaussian
  rw [hu,hv]
  exact ⟨Q.div_mem (Q.intCast_mem u) (meshQ n), Q.div_mem (Q.intCast_mem v) (meshQ n)⟩

/-- Identify the floor in the mathematical objective with an integer square root. -/
theorem integer_score {n : ℕ} (hn : 0 < n) {z : ℂ} {u v : ℤ}
    (hu : z.re = u / mesh n) (hv : z.im = v / mesh n) :
    down n ‖z‖ = (Nat.sqrt (u.natAbs^2 + v.natAbs^2) : ℝ) / mesh n := by
  let m := u.natAbs^2 + v.natAbs^2
  have hm := mesh_pos hn
  have sq : (‖z‖ * mesh n)^2 = (m:ℝ) := by
    rw [mul_pow, Complex.sq_norm, Complex.normSq_apply, hu, hv]
    simp only [m, Nat.cast_add, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
    field_simp
  have lo : (m.sqrt:ℝ) * m.sqrt ≤ m := by exact_mod_cast Nat.sqrt_le m
  have hi : (m:ℝ) < (m.sqrt + 1 : ℝ) * (m.sqrt + 1 : ℝ) := by
    exact_mod_cast Nat.lt_succ_sqrt m
  have hf : ⌊‖z‖ * mesh n⌋ = (m.sqrt:ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast]
    rw [← sq] at lo hi
    constructor
    · exact le_of_sq_le_sq (by simpa only [pow_two] using lo) (by positivity)
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by simpa only [pow_two] using hi)
  rw [down,hf, Int.cast_natCast]

theorem peakQ {n : ℕ} (hn : 0 < n) {b : Coeff} (hb : b ∈ tables n) : peak n b ∈ Q := by
  have h : peak n b ∈ samples n b :=
    Set.Nonempty.csSup_mem ⟨1, Set.mem_insert _ _⟩ (samples_finite hn b)
  rcases h with h | ⟨z,hz,h⟩
  · rw [h]; exact Q.one_mem
  rw [← h]
  have hp : Gaussian (poly (box n) b z) := by
    apply Finset.sum_induction _ Gaussian (fun _ _ => ga) gz
    intro i hi
    exact gm (gridQ (hb.2 i hi).1)
      (gm (gm (gp (gridQ hz.2.1) _) (gp (gridQ hz.2.2.1) _)) (gp (gridQ hz.2.2.2) _))
  exact hp.1

private lemma scoreQ (n : ℕ) (b : Coeff) {r : ℝ} (hr : r ∈ Q) : score n b r ∈ Q :=
  Q.sum_mem fun _ _ => Q.mul_mem (Q.div_mem (Q.intCast_mem _) (meshQ n)) (Q.pow_mem hr _)

theorem panelQ {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : r ∈ Q) : panel n r ∈ Q := by
  have h : panel n r ∈ entries n r :=
    Set.Nonempty.csSup_mem ⟨0, Set.mem_insert _ _⟩ (entries_finite hn r)
  rcases h with h | ⟨b,hb,h⟩
  · rw [h]; exact Q.zero_mem
  rw [← h]
  exact Q.div_mem (scoreQ n b hr) (Q.add_mem (peakQ hn hb) (errQ n))

section Polynomials
open Polynomial

def piece (n : ℕ) (b : Coeff) : ℝ[X] :=
  ∑ i ∈ box n, C (down n ‖b i‖ / (peak n b + err n)) * X ^ deg i

def family (n : ℕ) : Set ℝ[X] := insert 0 (piece n '' tables n)

private lemma pieces (n : ℕ) (x : ℝ) :
    (fun p : ℝ[X] => p.eval x) '' family n = entries n x := by
  have e (b : Coeff) : (piece n b).eval x = ratio n x b := by
    simp only [piece, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      ratio, score, Finset.sum_div, div_mul_eq_mul_div]
  simp only [family, Set.image_insert_eq, Set.image_image, eval_zero, e, entries]

private lemma degree_bound {n : ℕ} {p : ℝ[X]} (h : p ∈ family n) :
    p.natDegree ≤ 3*(n-1) := by
  rcases h with rfl | ⟨b,_,rfl⟩
  · simp
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  simp only [box, Finset.mem_product, Finset.mem_range] at hi
  unfold deg
  omega

/-- One finite family works simultaneously at every real argument.
Evaluation at 3(n-1)+1 distinct integers distinguishes its members. -/
theorem panel_as_max {n : ℕ} (hn : 0 < n) :
    (family n).Finite ∧
    (∀ p ∈ family n, p.natDegree ≤ 3*(n-1) ∧ ∀ k, p.coeff k ∈ Q) ∧
    ∀ r : ℝ, IsGreatest ((fun p : ℝ[X] => p.eval r) '' family n) (panel n r) := by
  refine ⟨?_,fun p hp => ⟨degree_bound hp,?_⟩,?_⟩
  · let d := 3*(n-1)+1
    let x : Fin d → ℝ := fun i => i.val
    have hx : Function.Injective x := Nat.cast_injective.comp Fin.val_injective
    let E : ℝ[X] → Fin d → ℝ := fun p i => p.eval (x i)
    have hm : Set.MapsTo E (family n) {v | ∀ i, v i ∈ entries n (x i)} := by
      intro p hp i
      rw [← pieces]
      exact ⟨p, hp, rfl⟩
    refine Set.Finite.of_injOn hm ?_ (Set.Finite.pi' fun _ => entries_finite hn _)
    intro p hp q hq he
    apply eq_of_natDegree_lt_card_of_eval_eq p q hx (fun i => congrFun he i)
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (max_le (degree_bound hp) (degree_bound hq))
  · intro k
    rcases hp with rfl | ⟨b,hb,rfl⟩
    · rw [coeff_zero]; exact Q.zero_mem
    unfold piece
    refine Finset.sum_induction _ (fun p : ℝ[X] => p.coeff k ∈ Q) ?_ ?_ ?_
    · intro p q hp hq
      rw [coeff_add]; exact Q.add_mem hp hq
    · rw [coeff_zero]; exact Q.zero_mem
    intro i _
    rw [coeff_C_mul_X_pow]
    split_ifs
    · exact Q.div_mem (Q.div_mem (Q.intCast_mem _) (meshQ n)) (Q.add_mem (peakQ hn hb) (errQ n))
    exact Q.zero_mem
  intro r
  rw [pieces]
  exact Set.Nonempty.isGreatest_csSup ⟨0,Set.mem_insert _ _⟩ (entries_finite hn r)

end Polynomials

theorem upperQ (n : ℕ) : upper n ∈ Q :=
  Q.div_mem (natCast_mem Q (index n)) (natCast_mem Q n)

theorem lowerQ (n : ℕ) {t : ℝ} (ht : t ∈ Q) : lower n t ∈ Q := by
  have h : tail n t ∈ Q := Q.mul_mem (ofNat_mem Q 2) (Q.sub_mem
    (Q.pow_mem (Q.inv_mem (Q.sub_mem Q.one_mem ht)) _)
    (Q.pow_mem (Q.sum_mem fun _ _ => Q.pow_mem ht _) _))
  exact Q.div_mem (Q.mul_mem ht (Q.sub_mem (upperQ n) (errQ n)))
    (Q.add_mem (Q.add_mem Q.one_mem (Q.mul_mem (ofNat_mem Q 2) h))
      (Q.mul_mem (ofNat_mem Q 3) (errQ n)))

theorem counterexampleQ {n : ℕ} (hn : 0 < n) {b : Coeff} (hb : b ∈ tables n)
    {r : ℝ} (hr : r ∈ Q) (i : Idx) : Gaussian (counterexample n b (peak n b) r i) := by
  let d := peak n b + err n
  let c := (d + score n b r) / 2
  let e := 2 * (c-d) / ((c + 2 * (n:ℝ)^3)^2 + 1)
  have hd : d ∈ Q := Q.add_mem (peakQ hn hb) (errQ n)
  have hc : c ∈ Q := Q.div_mem (Q.add_mem hd (scoreQ n b hr)) (ofNat_mem Q 2)
  have he : e ∈ Q := Q.div_mem (Q.mul_mem (ofNat_mem Q 2) (Q.sub_mem hc hd))
    (Q.add_mem (Q.pow_mem (Q.add_mem hc
      (Q.mul_mem (ofNat_mem Q 2) (Q.pow_mem (natCast_mem Q n) _))) _) Q.one_mem)
  change Gaussian (if i ∈ box n then
    (if i = 0 then 1 - (e:ℂ)*c else 0) + (e:ℂ)*b i else 0)
  split_ifs with hi h0
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact ga (gr (Q.sub_mem Q.one_mem (Q.mul_mem he hc))) (gm (gr he) (gridQ (hb.2 i hi).1))
  · exact ga gz (gm (gr he) (gridQ (hb.2 i hi).1))
  exact gz

def first : Coeff := fun i => if i = (1,0,0) then 1 else 0

/-- Allow any failing table at the first failure. This covers all ways of breaking ties. -/
def Output (n : ℕ) (s : Finset Idx) (a : Coeff) : Prop :=
  (n < index n ∧ s = {(1,0,0)} ∧ a = first) ∨
  (index n ≤ n ∧ s = box n ∧ ∃ b ∈ tables n,
    peak n b + err n < score n b (upper n) ∧ a = counterexample n b (peak n b) (upper n))

theorem output_exists (n : ℕ) : ∃ s a, Output n s a := by
  by_cases h : n < index n
  · exact ⟨_, _, Or.inl ⟨h,rfl,rfl⟩⟩
  have hi : stop n (index n) := Nat.find_spec (stops n)
  have hf : ¬ Test n (upper n) := hi.resolve_left h
  unfold Test at hf
  push Not at hf
  obtain ⟨b, hb, hg, D, hd, hp, he⟩ := hf
  exact ⟨_, _, Or.inr ⟨le_of_not_gt h, rfl, b, ⟨hb,hg⟩,
    lt_of_le_of_lt (add_le_add_left (peak_le hd hp) _) he, rfl⟩⟩

theorem output_spec {n : ℕ} (hn : 0 < n) {s : Finset Idx} {a : Coeff}
    (h : Output n s a) :
    supported s a ∧ Schur a ∧ 1 < mass s a (upper n) ∧ ∀ i, Gaussian (a i) := by
  rcases h with ⟨hi,rfl,rfl⟩ | ⟨_,rfl,b,hb,hf,rfl⟩
  · have hs : supported {(1,0,0)} first := by
      intro i h
      simp only [Finset.mem_singleton] at h
      simp [first,h]
    have hu : 1 < upper n := (one_lt_div (by positivity : (0:ℝ) < n)).2 (by exact_mod_cast hi)
    refine ⟨hs, ⟨(polynomial hs).1, ?_⟩, ?_, ?_⟩
    · intro z hz
      rw [(polynomial hs).2]
      simpa [poly,first,mon] using hz.1.le
    · simpa [mass,first,deg] using hu
    intro i
    unfold first
    split_ifs
    · exact go
    exact gz
  have hr := (exact_radius.2.1.trans (upper_strict hn)).le
  obtain ⟨hs,ha,hm⟩ := counterexample_spec hn hr hb.1 hb.2
    (peak_spec hn b).1 (peak_spec hn b).2 hf
  exact ⟨hs,ha,hm,counterexampleQ hn hb (upperQ n)⟩

/-- Each individual polynomial has a unique nonnegative crossing, even in the sentinel case. -/
theorem crossing {n : ℕ} (hn : 0 < n) {s : Finset Idx} {a : Coeff}
    (h : Output n s a) :
    ∃ r ∈ Set.Ico radius (upper n), ∀ x : ℝ, 0 ≤ x → (mass s a x = 1 ↔ x = r) := by
  obtain ⟨_,ha,hu,_⟩ := output_spec hn h
  have hl := (bohr_iff exact_radius.2.1.le).mp exact_radius.2.2.1 a ha s
  have hc : Continuous (mass s a) := by unfold mass; fun_prop
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (upper_strict hn).le hc.continuousOn
    (show (1:ℝ) ∈ Set.Icc (mass s a radius) (mass s a (upper n)) from ⟨hl,hu.le⟩)
  have hr' : r < upper n := lt_of_le_of_ne hr.2 (by rintro rfl; exact hu.ne' he)
  have hlt := hl.trans_lt hu
  unfold mass at hlt
  obtain ⟨i,hi,hpos⟩ := Finset.exists_lt_of_sum_lt hlt
  have hd : deg i ≠ 0 := by intro h0; simp [h0] at hpos
  have hp : 0 < ‖a i‖ := lt_of_le_of_ne (norm_nonneg _) (by
    intro h0; simp [← h0] at hpos)
  have strict : StrictMonoOn (mass s a) (Set.Ici 0) := by
    intro x hx y _ hxy
    change 0 ≤ x at hx
    exact Finset.sum_lt_sum
      (fun j _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le _) (norm_nonneg _))
      ⟨i,hi,mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx hd) hp⟩
  refine ⟨r,⟨hr.1,hr'⟩,fun x hx => ⟨fun hx' => ?_,fun eq => eq.symm ▸ he⟩⟩
  exact strict.injOn hx (exact_radius.2.1.le.trans hr.1) (hx'.trans he.symm)

theorem crossings_converge (s : ℕ → Finset Idx) (a : ℕ → Coeff) (r : ℕ → ℝ)
    (ho : ∀ n, 0 < n → Output n (s n) (a n))
    (hr : ∀ n, 0 < n → 0 ≤ r n ∧ mass (s n) (a n) (r n) = 1) :
    Tendsto r atTop (𝓝 radius) := by
  have h : ∀ᶠ n in atTop, r n ∈ Set.Ico radius (upper n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨x,hx,he⟩ := crossing hn (ho n hn)
    rwa [(he (r n) (hr n hn).1).mp (hr n hn).2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper_limit
    (h.mono fun _ hn => hn.1) (h.mono fun _ hn => hn.2.le)

#print axioms integer_score
#print axioms panel_as_max
#print axioms panelQ
#print axioms lowerQ
#print axioms upperQ
#print axioms output_exists
#print axioms output_spec
#print axioms crossing
#print axioms crossings_converge

end Tridisc.Verification
