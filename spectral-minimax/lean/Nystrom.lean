module
public import Nystrom.Symmetry
public import Nystrom.Sampling
public import Nystrom.Monotone

@[expose] public section
noncomputable section
namespace Nystrom

private theorem ordered_pairs (g : Idx → Idx → ℝ) (z : ℝ)
    (h1 : z ≤ g 0 1) (h2 : z ≤ g 2 3) (h3 : z ≤ g 0 2)
    (h4 : z ≤ g 1 3) (h5 : z ≤ g 0 3) (h6 : z ≤ g 1 2)
    (i j : Idx) (lt : i < j) : z ≤ g i j := by
  fin_cases i <;> fin_cases j <;> first | assumption | exact absurd lt (by decide)

/-- Each unordered pair occurs exactly once under the increasing-index convention. -/
theorem minimum (K : Mat) :
    IsLeast {v : ℝ | ∃ i j : Idx, i < j ∧ v = err K i j} (best K) := by
  let S := {v : ℝ | ∃ i j : Idx, i < j ∧ v = err K i j}
  have close {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : min x y ∈ S := by
    rcases min_choice x y with e|e <;> rw [e] <;> assumption
  refine ⟨close (close ⟨0,1,by decide,rfl⟩ ⟨2,3,by decide,rfl⟩)
    (close (close ⟨0,2,by decide,rfl⟩ ⟨1,3,by decide,rfl⟩)
      (close ⟨0,3,by decide,rfl⟩ ⟨1,2,by decide,rfl⟩)),?_⟩
  rintro v ⟨i,j,lt,rfl⟩
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩,h5,h6⟩ := (best_iff (K := K)).mp le_rfl
  exact ordered_pairs _ _ h1 h2 h3 h4 h5 h6 i j lt

def F (t : ℝ) := sSup {v : ℝ | ∃ Q, Orthogonal Q ∧ v = best (kernel t Q)}

theorem exact_result {t : ℝ} (ht : 1 < t) :
    IsGreatest {v : ℝ | ∃ K, SPD K ∧ Prescribed t K ∧ v = best K} (sharp t) ∧
    F t = sharp t ∧
    (∀ K, Prescribed t K → expected K = volume t ∧ best K < expected K) ∧
    F t / volume t = ratio t ∧ ratio t < 1 := by
  have e : F t = sharp t := (maximum ht).csSup_eq
  rw [e]
  refine ⟨?_,rfl,?_,ratio_exact ht⟩
  · obtain ⟨ho,hw⟩ := witness_spec ht
    refine ⟨⟨kernel t (witness t),positive ht ho,⟨_,ho,rfl⟩,hw.symm⟩,?_⟩
    rintro _ ⟨K,_,⟨Q,ho,rfl⟩,rfl⟩
    exact upper ht ho
  · rintro _ ⟨Q,ho,rfl⟩
    rw [mean ht ho]
    exact ⟨rfl,(upper ht ho).trans_lt (gap ht)⟩

end Nystrom

#check Nystrom.exact_result
#print axioms Nystrom.exact_result
#print axioms Nystrom.minimum
#print axioms Nystrom.schur
#print axioms Nystrom.witness_spec
#print axioms Nystrom.classification
#print axioms Nystrom.elementary
#print axioms Nystrom.existence
#print axioms Nystrom.limit_one
#print axioms Nystrom.limit_infty
#print axioms Nystrom.decreasing
#print axioms Nystrom.ratio_lower
#print axioms Nystrom.uniqueness
#print axioms Nystrom.five_ties
