module
public import Nystrom.Minors

@[expose] public section
noncomputable section
namespace Nystrom
open Matrix

def six (g : Idx → Idx → ℝ) :=
  g 0 1 + g 2 3 + g 0 2 + g 1 3 + g 0 3 + g 1 2

def weight (K : Mat) (i j : Idx) := (block K i j).det
def total (K : Mat) := six (weight K)
def expected (K : Mat) := six (fun i j => weight K i j * err K i j) / total K

def e₂ (v : Idx → ℝ) := six fun i j => v i * v j
def e₃ (v : Idx → ℝ) :=
  v 0*v 1*v 2 + v 0*v 1*v 3 + v 0*v 2*v 3 + v 1*v 2*v 3

variable {Q : Mat} {t : ℝ}

theorem elementary (t : ℝ) :
    e₂ ![1,1,t,t] = t^2+4*t+1 ∧ e₃ ![1,1,t,t] = 2*t*(t+1) ∧
    3 * e₃ ![1,1,t,t] / e₂ ![1,1,t,t] = volume t := by
  have m : e₂ ![1,1,t,t] = t^2+4*t+1 := by simp [e₂,six]; ring
  have n : e₃ ![1,1,t,t] = 2*t*(t+1) := by simp [e₃]; ring
  refine ⟨m,n,?_⟩
  rw [m,n,volume]
  ring

theorem normalizer (ho : Orthogonal Q) (t : ℝ) :
    total (kernel t Q) = t^2+4*t+1 := by
  unfold total six weight
  rw [(block_data ho s01 t).2,(block_data ho s01.swap t).2,
      (block_data ho s02 t).2,(block_data ho s02.swap t).2,
      (block_data ho s03 t).2,(block_data ho s03.swap t).2]
  linear_combination (t-1)^2 * (minor_data ho s01).1

theorem mean (ht : 1 < t) (ho : Orthogonal Q) : expected (kernel t Q) = volume t := by
  have aux (i j : Idx) (hne : i ≠ j) :
      weight (kernel t Q) i j * err (kernel t Q) i j =
      t * trace (block (kernel t Q) i j) := by
    rw [weight,trace_formula ht ho hne,
      mul_div_cancel₀ _ (block_pos (positive ht ho) hne).det_pos.ne']
  rw [expected,normalizer ho,volume,six,
    aux 0 1 s01.left,aux 2 3 s01.right,aux 0 2 s02.left,
    aux 1 3 s02.right,aux 0 3 s03.left,aux 1 2 s03.right]
  rw [(block_data ho s01 t).1,(block_data ho s01.swap t).1,
      (block_data ho s02 t).1,(block_data ho s02.swap t).1,
      (block_data ho s03 t).1,(block_data ho s03.swap t).1]
  ring

end Nystrom
