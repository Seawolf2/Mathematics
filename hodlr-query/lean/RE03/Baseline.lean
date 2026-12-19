module
public import RE03.Oracle
public import Mathlib.Analysis.Matrix.Normed

/-! An unconditional measurable approximation algorithm and a zero-query obstruction. -/
@[expose] public section
noncomputable section
namespace RE03
open Matrix MeasureTheory TopologicalSpace
open scoped Matrix.Norms.Elementwise
variable {k n h : ℕ}

theorem closed_rank (k n : ℕ) : IsClosed {A : Mat n | A.rank ≤ k} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro A hA
  obtain ⟨V,U,e,_,_,he⟩ := A.exists_rank_normal_form
  let f : Fin A.rank → Fin n := fun i => e.symm (Sum.inl i)
  let M : Mat n → Mat A.rank := fun B => (V * B * U).submatrix f f
  have cm : Continuous M :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_submatrix f f
  refine ⟨{B | (M B).det ≠ 0}, ?_, isOpen_ne_fun cm.matrix_det continuous_const, ?_⟩
  · intro B hb hB
    have hi : IsUnit (M B) :=
      (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hb)
    have eq := (M B).rank_of_isUnit hi
    rw [Fintype.card_fin] at eq
    have le : (M B).rank ≤ B.rank :=
      ((V * B * U).rank_submatrix_le f f).trans
        ((rank_mul_le_left (V * B) U).trans (rank_mul_le_right V B))
    exact hA (eq.symm.le.trans (le.trans hB))
  · have one : M A = 1 := by
      unfold M
      rw [he]
      ext i j
      simp [f]
    change (M A).det ≠ 0
    rw [one, det_one]
    exact one_ne_zero

theorem closed_proper (k h : ℕ) : IsClosed {A | Proper k h A} := by
  induction h with
  | zero => exact isClosed_univ
  | succ h ih =>
    have hs (i j : Bool) : Continuous (fun B : Mat (size k (h+1)) => sub B i j) :=
      continuous_id.matrix_submatrix _ _
    exact (ih.preimage (hs false false)).inter
      (((closed_rank k _).preimage (hs false true)).inter
        (((closed_rank k _).preimage (hs true false)).inter (ih.preimage (hs true true))))

theorem opt_zero_iff (A : Mat (size k h)) : optSq k h A = 0 ↔ Proper k h A := by
  refine ⟨fun hz => ?_, exact_input⟩
  have cl : A ∈ closure {B | Proper k h B} := by
    erw [Metric.mem_closure_iff]
    intro δ hδ
    have ex : (errors A (Proper k h)).Nonempty := ⟨_,0,zero_proper k h,rfl⟩
    obtain ⟨_,⟨B,hB,rfl⟩,hlt⟩ :=
      exists_lt_of_csInf_lt ex (show optSq k h A < δ^2 by rw [hz]; positivity)
    refine ⟨B,hB,?_⟩
    rw [dist_eq_norm, Matrix.norm_lt_iff hδ]
    intro i j
    have row : (A i j-B i j)^2 ≤ ∑ l, (A i l-B i l)^2 :=
      Finset.single_le_sum (f := fun l => (A i l-B i l)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have le : (∑ l, (A i l-B i l)^2) ≤ loss A B :=
      Finset.single_le_sum (f := fun t => ∑ l, (A t l-B t l)^2)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ i)
    rw [Matrix.sub_apply, Real.norm_eq_abs, abs_lt]
    constructor <;> nlinarith
  rwa [(closed_proper k h).closure_eq] at cl

/-- A countable search suffices for positive tolerance. The tests compare against
all competitors, hence are closed, even without a measurable SVD primitive. -/
theorem selector (k h : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ f : Mat (size k h) → Mat (size k h), Measurable f ∧
      ∀ A, Proper k h (f A) ∧ loss A (f A) ≤ (1+ε)^2*optSq k h A := by
  classical
  let _sc : SecondCountableTopology (Mat (size k h)) :=
    inferInstanceAs (SecondCountableTopology (Fin (size k h) → Fin (size k h) → ℝ))
  let s : Set (Mat (size k h)) := {B | Proper k h B}
  let _inh : Nonempty ↥s := ⟨⟨0,zero_proper k h⟩⟩
  let d := denseSeq ↥s
  let c := (1+ε)^2
  have hc : 1 < c := by unfold c; nlinarith
  let test (A : (Mat (size k h))) (i : ℕ) : Prop :=
    Proper k h A ∨ ∀ B : ↥s, loss A (d i).val ≤ c*loss A B.val
  have hm (i : ℕ) : MeasurableSet {A | test A i} := by
    change MeasurableSet ({A | Proper k h A} ∪ {A | ∀ B : ↥s, loss A (d i).val ≤ c*loss A B.val})
    rw [Set.ofPred_forall]
    refine (closed_proper k h).measurableSet.union (IsClosed.measurableSet (isClosed_iInter ?_))
    intro B
    apply isClosed_le <;> unfold loss <;> fun_prop
  have ex (A : (Mat (size k h))) : ∃ i, test A i := by
    by_cases ha : Proper k h A
    · exact ⟨0,Or.inl ha⟩
    have ho := (opt_nonneg k h A).lt_of_ne (fun e => ha ((opt_zero_iff A).mp e.symm))
    have nonempty : (errors A (Proper k h)).Nonempty := ⟨_,0,zero_proper k h,rfl⟩
    obtain ⟨_,⟨B,hB,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt nonempty
      (show optSq k h A < c*optSq k h A by nlinarith)
    have op : IsOpen {B : ↥s | loss A B.val < c*optSq k h A} := by
      apply isOpen_lt _ continuous_const
      unfold loss
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      exact (continuous_const.sub (continuous_subtypeVal.matrix_elem i j)).pow 2
    obtain ⟨i,hi⟩ := (denseRange_denseSeq ↥s).exists_mem_open op ⟨⟨B,hB⟩,hlt⟩
    have lt : loss A (d i).val < c*optSq k h A := hi
    exact ⟨i,Or.inr (fun C => lt.le.trans
      (mul_le_mul_of_nonneg_left (proper_loss C.property) (by linarith)))⟩
  let j (A : (Mat (size k h))) := Nat.find (ex A)
  let f (A : (Mat (size k h))) := if Proper k h A then A else (d (j A)).val
  have hj : Measurable j := measurable_find ex hm
  have hd : Measurable (fun i => (d i).val) := Measurable.of_discrete
  refine ⟨f, Measurable.ite (closed_proper k h).measurableSet measurable_id (hd.comp hj), ?_⟩
  intro A
  by_cases ha : Proper k h A
  · simp [f,ha,exact_input ha,loss_zero.mpr (rfl : A = A)]
  · unfold f
    rw [ite_eq_right ha]
    refine ⟨(d (j A)).property, ?_⟩
    have g : ∀ B : ↥s, loss A (d (j A)).val ≤ c*loss A B.val := (Nat.find_spec (ex A)).resolve_left ha
    change loss A (d (j A)).val ≤ c*optSq k h A
    rw [← div_le_iff₀' (show 0 < c by linarith)]
    refine le_csInf (show (errors A (Proper k h)).Nonempty from ⟨_,0,zero_proper k h,rfl⟩) ?_
    rintro _ ⟨B,hB,rfl⟩
    exact (div_le_iff₀' (by linarith : 0 < c)).mpr (g ⟨B,hB⟩)

theorem feasible_full (k h : ℕ) {ε : ℝ} (he : 0 < ε) : Feasible k h ε (size k h) := by
  obtain ⟨f,hf,good⟩ := selector k h he
  let t := readColumns (size k h)
  let s := { t with finish := f ∘ t.finish, finishes := hf.comp t.finishes }
  refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, s, ?_⟩
  intro A
  have e : s.run A = fun _ => f A := by
    funext ω
    cases ω
    have eq (i : ℕ) : s.history A i = t.history A i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        funext ω j
        simp only [Strategy.history, ih]
        rfl
    change f (t.finish ((), s.history A (size k h) ())) = f A
    rw [eq]
    exact congrArg f (read_correct A)
  rw [e]
  refine ⟨fun _ => (good A).1, ?_⟩
  have hs : success k h ε A (fun _ : Unit => f A) = Set.univ :=
    Set.eq_univ_of_forall fun _ => (good A).2
  rw [hs, probReal_univ]
  norm_num


theorem lowRank_proper (k h : ℕ) (A : Mat (size k h)) (ha : A.rank ≤ k) : Proper k h A := by
  induction h with
  | zero => trivial
  | succ h ih =>
    have le (i j : Bool) : (sub A i j).rank ≤ k :=
      (A.rank_submatrix_le _ _).trans ha
    exact ⟨ih _ (le _ _), le _ _, le _ _, ih _ (le _ _)⟩

theorem no_zero {k : ℕ} (hk : 0 < k) (h : ℕ) (ε : ℝ) : ¬Feasible k h ε 0 := by
  rintro ⟨Ω,inst,μ,prob,s,hs⟩
  let n := size k h
  have hn : 0 < n := by unfold n; rw [size_eq]; positivity
  let U : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun _ _ => 1
  let A := U * Uᵀ
  have ra : A.rank ≤ k := (rank_mul_le_left _ _).trans (U.rank_le_width.trans hk)
  have ne : (0 : Mat n) ≠ A := by
    intro e
    let i : Fin n := ⟨0,hn⟩
    have hh := congrArg (fun M : Mat n => M i i) e
    simp [A,U,Matrix.mul_apply] at hh
  let E := success k h ε 0 (s.run 0)
  let F := success k h ε A (s.run A)
  have subF : F ⊆ Eᶜ := by
    intro ω hf he
    change loss A (s.run A ω) ≤ (1+ε)^2 * optSq k h A at hf
    change loss 0 (s.run 0 ω) ≤ (1+ε)^2 * optSq k h 0 at he
    rw [exact_input (lowRank_proper k h A ra), mul_zero] at hf
    rw [exact_input (zero_proper k h), mul_zero] at he
    have a := loss_zero.mp (le_antisymm hf (loss_nonneg _ _))
    have b := loss_zero.mp (le_antisymm he (loss_nonneg _ _))
    exact ne (b.trans a.symm)
  have add := measureReal_add_measureReal_compl (μ := μ)
    (measurable_success (k:=k) (h:=h) ε 0 (s.measurable_run 0))
  rw [probReal_univ] at add
  have e : 99/100 ≤ μ.real E := (hs 0).2
  have f : 99/100 ≤ μ.real Eᶜ := (hs A).2.trans (measureReal_mono subF)
  linarith

theorem baseline_bounds {k : ℕ} (hk : 0 < k) (h : ℕ) {ε : ℝ} (he : 0 < ε) :
    1 ≤ qStar k h ε ∧ qStar k h ε ≤ 2^h*k := by
  have full := feasible_full k h he
  have qmem : Feasible k h ε (qStar k h ε) :=
    Nat.sInf_mem (s := {q | Feasible k h ε q}) ⟨_,full⟩
  constructor
  · exact Nat.one_le_iff_ne_zero.mpr (fun e => no_zero hk h ε (e ▸ qmem))
  · rw [←size_eq]
    exact Nat.sInf_le (s := {q | Feasible k h ε q}) full

end RE03
