module
public import PF01.Bound
public import PF01.Sphere

@[expose] public section
noncomputable section
open Module
namespace PF01

theorem interval_nine : 5 ≤ psdRank (problem 9) ∧ psdRank (problem 9) ≤ 6 :=
  ⟨lower_nine, upper_problem (a := 3) (b := 3) (by decide) (by decide)⟩

theorem seven_eight :
    4 ≤ psdRank (problem 7) ∧ psdRank (problem 7) ≤ psdRank (problem 8) ∧
      psdRank (problem 8) ≤ 5 := by
  refine ⟨?_, monotone_step 7,upper_problem (a := 2) (b := 3) (by decide) (by decide)⟩
  obtain ⟨_,A,B,h⟩ := rank_spec (M := problem 7) ⟨7,feasible_meet (by decide) _ _⟩
  have p := h.rank_bound
  rw [rank_problem (by decide)] at p
  by_contra! hl
  interval_cases h : psdRank (problem 7) <;> simp_all

end PF01
