module
public import PF01.Projection
public import Mathlib.Tactic.IntervalCases

/-! Disjoint differences anticommute. Five independent ones cannot fit. -/
@[expose] public section
noncomputable section
open Matrix Finset Module
open scoped MatrixOrder
namespace PF01
variable {A B : Half → Four} {X Y : Vec 8 →ₗ[ℝ] Four} {V : Four} {t : Half → ℝ}

theorem trace_nonneg {C D : Four} (hc : C.PosSemidef) (hd : D.PosSemidef) :
    0 ≤ trace (C * D) := by
  let R := CFC.sqrt C
  have hr : Rᴴ = R := (CFC.sqrt_nonneg C).posSemidef.isHermitian.eq
  have eq : R * R = C := CFC.sqrt_mul_sqrt_self C hc.nonneg
  have e := (hd.mul_mul_conjTranspose_same R).trace_nonneg
  rw [trace_mul_cycle,hr,eq] at e
  exact e

theorem swap_indef (h : Model A B X Y V t) : Indef (X (diff 0 1)) := by
  let s : Half := ⟨{0,2,3,4},by decide⟩
  let u : Half := ⟨{1,2,3,4},by decide⟩
  have e : diff 0 1 = bits s.val - bits u.val := by
    funext i; fin_cases i <;> norm_num [s,u,bits,diff,e,Pi.single_apply]
  rw [e,map_sub,← h.left,← h.left]
  have m : m8 s s = 4 := by change (↑((s.val ∩ s.val).card) : ℝ) = 4; rw [inter_self,s.property]; norm_num
  have n : m8 u u = 4 := by change (↑((u.val ∩ u.val).card) : ℝ) = 4; rw [inter_self,u.property]; norm_num
  have p : m8 s u = 3 := by
    change (↑((s.val ∩ u.val).card) : ℝ) = 3
    rw [show (s.val ∩ u.val).card = 3 by decide]; norm_num
  have q : m8 u s = 3 := by simpa [m8,meet,inter_comm] using p
  constructor
  · intro hp
    have w := trace_nonneg hp (h.fact.right u)
    rw [sub_mul,trace_sub,h.fact.pair,h.fact.pair,p,n] at w; norm_num at w
  · intro hn
    rw [neg_sub] at hn
    have w := trace_nonneg hn (h.fact.right s)
    rw [sub_mul,trace_sub,h.fact.pair,h.fact.pair,q,m] at w; norm_num at w

theorem rect {p q z : Four}
    (h0 : z*z=z) (h1 : (z+p)*(z+p)=z+p) (h2 : (z+q)*(z+q)=z+q)
    (h3 : (z+p+q)*(z+p+q)=z+p+q) : p*q + q*p = 0 := by
  calc
    _ = (z+p+q)*(z+p+q) - (z+p)*(z+p) - (z+q)*(z+q) + z*z := by noncomm_ring
    _ = 0 := by rw [h3,h1,h2,h0]; abel

theorem anti (h : Model A B X Y V t) (x : X 1 = 1) (a b : Pt)
    (ha : a ≠ 0 ∧ a ≠ 1) (hb : b ≠ 0 ∧ b ≠ 1) :
    X (diff a b) * X (diff 0 1) + X (diff 0 1) * X (diff a b) = 0 := by
  obtain ⟨s,hs,hi,hj,ha',hb'⟩ := outside 0 1 a b
  let z := e 1 + (e b + bits s)
  have id (v : Vec 8) (hv : ∃ u : Half, bits u.val = v) : X v * X v = X v := by
    obtain ⟨u,rfl⟩ := hv
    rw [← h.left]; exact projections h x u
  apply rect (z := X z)
  · exact id _ (corner hs hj hb' hb.2)
  · rw [← map_add, show z + diff a b = e 1 + (e a + bits s) by unfold z diff; abel]
    exact id _ (corner hs hj ha' ha.2)
  · rw [← map_add, show z + diff 0 1 = e 0 + (e b + bits s) by unfold z diff; abel]
    exact id _ (corner hs hi hb' hb.1)
  · rw [← map_add,← map_add, show z + diff a b + diff 0 1 = e 0 + (e a + bits s) by
      unfold z diff; abel]
    exact id _ (corner hs hi ha' ha.1)

theorem noModel : ¬HasModel := by
  intro hm
  obtain ⟨A,B,X,Y,V,t,h,x⟩ := normalize hm
  let P := X (diff 0 1)
  let W := space A ⊓ LinearMap.ker (LinearMap.mulRight ℝ P + LinearMap.mulLeft ℝ P)
  have p : P ∈ sym 4 := symSpace h.fact.left (by rw [← h.range]; exact ⟨_,rfl⟩)
  have d := (spectralBounds P p W (inf_le_left.trans (symSpace h.fact.left))).2
    (swap_indef h)
  have w : finrank ℝ W ≤ 4 := d.2 (fun _ hz => hz.2)
  have rest (a : Pt) (ha : a ≠ 0 ∧ a ≠ 1) : X (diff a 2) ∈ W :=
    ⟨by rw [← h.range]; exact ⟨_,rfl⟩, anti h x a 2 ha (by decide)⟩
  let U := Submodule.span ℝ {X (e 0)} ⊔
    (Submodule.span ℝ {X (e 1)} ⊔ (Submodule.span ℝ {X (e 2)} ⊔ W))
  have u : finrank ℝ U ≤ 7 := by
    unfold U
    change _ ≤ 1 + (1 + (1 + 4))
    apply (dimInsert _ _).trans
    apply Nat.add_le_add_left
    apply (dimInsert _ _).trans
    apply Nat.add_le_add_left
    exact (dimInsert _ _).trans (Nat.add_le_add_left w 1)
  have le : LinearMap.range X ≤ U := by
    apply range_cover
    intro a
    by_cases ha : a = 0
    · subst a; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
    apply Submodule.mem_sup_right
    by_cases hb : a = 1
    · subst a; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
    apply Submodule.mem_sup_right
    have eq : X (e a) = X (e 2) + X (diff a 2) := by unfold diff; rw [map_sub]; abel
    rw [eq]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) (rest a ⟨ha,hb⟩)
  have hh := (Submodule.finrank_mono le).trans u
  rw [LinearMap.finrank_range_of_inj h.injective] at hh
  simp [Vec] at hh

theorem eight_exclusions {A B : Half → Four} (h : Factors m8 A B) :
    (finrank ℝ (space A) = 8 ∧ finrank ℝ (space B) = 10) ∨
    (finrank ℝ (space A) = 9 ∧ finrank ℝ (space B) = 9) ∨
    (finrank ℝ (space A) = 10 ∧ finrank ℝ (space B) = 8) := by
  have l := h.lower
  have b := h.pair_bound
  rw [rank8] at l b
  have d : finrank ℝ (sym 4) ≤ 10 := dimSym
  have e : finrank ℝ (space A) ≤ 8 → finrank ℝ (space B) ≤ 9 → False :=
    fun i j => noModel (eightModel h i j)
  have f : finrank ℝ (space B) ≤ 8 → finrank ℝ (space A) ≤ 9 → False :=
    fun i j => noModel (eightModel (flipMeet h) i j)
  change 8 ≤ finrank ℝ (space A) ∧ 8 ≤ finrank ℝ (space B) at l
  change finrank ℝ (space A) + finrank ℝ (space B) ≤ finrank ℝ (sym 4) + 8 at b
  exact (show ∀ a b c : ℕ, 8 ≤ a ∧ 8 ≤ b → a + b ≤ c + 8 → c ≤ 10 →
      (a ≤ 8 → b ≤ 9 → False) → (b ≤ 8 → a ≤ 9 → False) →
      (a = 8 ∧ b = 10) ∨ (a = 9 ∧ b = 9) ∨ (a = 10 ∧ b = 8) by
        intro a b c hl hb hd he hf
        by_cases ha : a ≤ 8
        · have : ¬ b ≤ 9 := he ha
          omega
        by_cases ht : b ≤ 8
        · have : ¬ a ≤ 9 := hf ht
          omega
        omega) _ _ _ l b d e f

theorem no_four_nine : ¬Feasible (problem 9) 4 := by
  rintro ⟨_,A,B,h⟩
  exact noModel (nineModel h)

theorem lower_nine : 5 ≤ psdRank (problem 9) := by
  have f := rank_spec (M := problem 9) ⟨9,feasible_meet (by decide) _ _⟩
  have n : psdRank (problem 9) ≠ 4 := by
    intro e; rw [e] at f; exact no_four_nine f
  obtain ⟨_,A,B,h⟩ := f
  have p := h.rank_bound
  rw [rank_problem (by decide)] at p
  by_contra! hl
  interval_cases h : psdRank (problem 9) <;> simp_all

theorem lower_from_nine {n : ℕ} (hn : 9 ≤ n) : 5 ≤ psdRank (problem n) :=
  lower_nine.trans (monotone_nat_of_le_succ monotone_step hn)

end PF01
