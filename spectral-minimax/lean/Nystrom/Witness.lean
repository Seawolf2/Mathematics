module
public import Nystrom.Minors

@[expose] public section
noncomputable section
namespace Nystrom
open Matrix

def frame (x y z : ℝ) : Mat :=
  !![0, 0, x, x;
     z, z, y, -y;
     y, y, -z, z;
     x, -x, 0, 0]

def witness (t : ℝ) :=
  frame (√(1/2)) (√(c t / (2*h t))) (√(2*a t / h t))

theorem frame_ortho {x y z : ℝ} (hx : x^2 = 1/2) (hyz : y^2 + z^2 = 1/2) :
    Orthogonal (frame x y z) := by
  unfold Orthogonal
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_succ,frame,Matrix.one_apply] <;>
    linarith only [hx,hyz]

variable {t : ℝ}

theorem witness_spec (ht : 1 < t) :
    Orthogonal (witness t) ∧ best (kernel t (witness t)) = sharp t := by
  obtain ⟨ha,hb,hc,hh,hd⟩ := params ht
  let x : ℝ := √(1/2)
  let y := √(c t / (2*h t))
  let z := √(2*a t / h t)
  have hx : x^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hy : y^2 = c t / (2*h t) := Real.sq_sqrt (by positivity)
  have hz : z^2 = 2*a t / h t := Real.sq_sqrt (by positivity)
  have ho : Orthogonal (frame x y z) := by
    apply frame_ortho hx
    rw [hy,hz]
    field_simp
    unfold h
    ring
  refine ⟨ho,le_antisymm (upper ht ho) ?_⟩
  have f : a t * (2*y*x)^2 = d t := by
    rw [mul_pow,mul_pow,hx,hy]
    field_simp
    linarith only [hd]
  have g : c t * (x*z)^2 = d t := by
    rw [mul_pow,hx,hz]
    field_simp
    linarith only [hd]
  have f' : b t * (2*y*x)^2 ≤ d t := by
    rw [← f]
    exact mul_le_mul_of_nonneg_right hb.le (sq_nonneg _)
  unfold c at g
  change sharp t ≤ best (kernel t (frame x y z))
  rw [best_iff,test ht ho s01,test ht ho s01.swap,test ht ho s02,test ht ho s02.swap,
      test ht ho s03,test ht ho s03.swap]
  norm_num [cost,w,frame]
  repeat' first | constructor | linarith only [f,f',g]

theorem maximum (ht : 1 < t) :
    IsGreatest {v : ℝ | ∃ Q, Orthogonal Q ∧ v = best (kernel t Q)} (sharp t) := by
  obtain ⟨ho,he⟩ := witness_spec ht
  refine ⟨⟨witness t,ho,he.symm⟩,?_⟩
  rintro v ⟨Q,hQ,rfl⟩
  exact upper ht hQ

end Nystrom
