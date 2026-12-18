module
public import Nystrom.Schur
public import Nystrom.Bound

@[expose] public section
noncomputable section
namespace Nystrom
open Matrix

def w (Q : Mat) (i j : Idx) := Q 2 i * Q 3 j - Q 2 j * Q 3 i

variable {Q : Mat} {i j k l : Idx} {t : ℝ}

theorem plucker (Q : Mat) :
    w Q 0 1*w Q 2 3 - w Q 0 2*w Q 1 3 + w Q 0 3*w Q 1 2 = 0 := by
  unfold w
  ring

theorem entry (Q : Mat) (i j : Idx) :
    projector Q i j = Q 2 i * Q 2 j + Q 3 i * Q 3 j := by
  simp [projector,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.diagonal_apply]

theorem leverage (ho : Orthogonal Q) (i : Idx) :
    ∑ j, (w Q i j)^2 = projector Q i i := by
  have r (u v : Idx) : ∑ j, Q u j * Q v j = (1 : Mat) u v := by
    simpa only [Matrix.mul_apply,transpose_apply] using
      congrArg (fun M : Mat => M u v) (show Q * Qᵀ = 1 from ho)
  have r2 := r 2 2
  have r3 := r 3 3
  have r23 := r 2 3
  norm_num [Matrix.one_apply, Fin.sum_univ_succ] at r2 r3 r23
  rw [entry]
  norm_num [Fin.sum_univ_succ,w]
  linear_combination (Q 2 i)^2 * r3 + (Q 3 i)^2 * r2 - 2*Q 2 i*Q 3 i*r23

theorem minor_data (ho : Orthogonal Q) (s : Split i j k l) :
    w Q i j ^ 2 + w Q k l ^ 2 + w Q i k ^ 2 + w Q j l ^ 2 +
      w Q i l ^ 2 + w Q j k ^ 2 = 1 ∧
    projector Q i i + projector Q j j = 1 + w Q i j ^ 2 - w Q k l ^ 2 := by
  have r (x : Idx) := leverage ho x
  have tr : ∑ x, projector Q x x = 2 := (plane_of_ortho ho).2.2
  simp only [s.sum] at r tr
  have flip (x y : Idx) : w Q y x ^ 2 = w Q x y ^ 2 := by unfold w; ring
  have self (x : Idx) : w Q x x = 0 := by unfold w; ring
  have ri := r i
  have rj := r j
  have rk := r k
  have rl := r l
  rw [self] at ri
  rw [self,flip i j] at rj
  rw [self,flip i k,flip j k] at rk
  rw [self,flip i l,flip j l,flip k l] at rl
  constructor <;> linarith only [ri,rj,rk,rl,tr]

theorem block_data (ho : Orthogonal Q) (s : Split i j k l) (t : ℝ) :
    trace (block (kernel t Q) i j) = 2 + (t-1)*(1+w Q i j ^ 2-w Q k l ^ 2) ∧
    (block (kernel t Q) i j).det =
      1 + (t-1)*(1+w Q i j ^ 2-w Q k l ^ 2) + (t-1)^2*w Q i j ^ 2 := by
  have e : projector Q i i * projector Q j j - projector Q i j * projector Q j i =
      w Q i j ^ 2 := by simp only [entry,w]; ring
  have ne := s.left
  rw [← (minor_data ho s).2,affine ho,trace_fin_two,det_fin_two]
  simp [block,pick,ne,ne.symm]
  constructor
  · ring
  · linear_combination (t-1)^2 * e

theorem margin (ho : Orthogonal Q) (s : Split i j k l) (t : ℝ) :
    t * trace (block (kernel t Q) i j) - sharp t * (block (kernel t Q) i j).det =
    d t - cost t (w Q i j) (w Q k l) := by
  rw [(block_data ho s t).1,(block_data ho s t).2]
  unfold d cost a b
  ring

theorem test (ht : 1 < t) (ho : Orthogonal Q) (s : Split i j k l) :
    sharp t ≤ err (kernel t Q) i j ↔ cost t (w Q i j) (w Q k l) ≤ d t := by
  rw [trace_formula ht ho s.left,
    le_div_iff₀ (block_pos (positive ht ho) s.left).det_pos]
  constructor <;> intro hq <;> linarith only [hq,margin ho s t]

theorem strict_test (ht : 1 < t) (ho : Orthogonal Q) (s : Split i j k l) :
    sharp t < err (kernel t Q) i j ↔ cost t (w Q i j) (w Q k l) < d t := by
  rw [trace_formula ht ho s.left,
    lt_div_iff₀ (block_pos (positive ht ho) s.left).det_pos]
  constructor <;> intro hq <;> linarith only [hq,margin ho s t]

theorem upper (ht : 1 < t) (ho : Orthogonal Q) : best (kernel t Q) ≤ sharp t := by
  by_contra! e
  simp only [best,lt_min_iff] at e
  exact obstruction ht (minor_data ho s01).1 (plucker Q)
    ((strict_test ht ho s01).mp e.1.1) ((strict_test ht ho s01.swap).mp e.1.2)
    ((strict_test ht ho s02).mp e.2.1.1) ((strict_test ht ho s02.swap).mp e.2.1.2)
    ((strict_test ht ho s03).mp e.2.2.1) ((strict_test ht ho s03.swap).mp e.2.2.2)

end Nystrom
