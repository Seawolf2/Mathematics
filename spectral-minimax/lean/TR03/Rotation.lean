module
public import TR03.Four
@[expose] public section
noncomputable section
namespace TR03
open Matrix Nystrom

def rotate (x r s : ℝ) : Mat :=
  !![x,-x,0,0; r,r,s,s; 0,0,x,-x; s,s,-r,-r]

def mixed (a c X Y Z : ℝ) : Mat :=
  !![(a+X)/2,(X-a)/2,Z,Z;
     (X-a)/2,(a+X)/2,Z,Z;
     Z,Z,(c+Y)/2,(Y-c)/2;
     Z,Z,(Y-c)/2,(c+Y)/2]

theorem orth {x r s : ℝ} (hx : x^2 = 1/2) (hr : r^2+s^2 = 1/2) :
    Orthogonal (rotate x r s) := by
  unfold Orthogonal
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_succ,rotate,Matrix.one_apply] <;>
    linarith only [hx,hr]

theorem mix {b d X : ℝ} (lo : d ≤ X) (hi : X ≤ b) :
    ∃ r s : ℝ, r^2+s^2 = 1/2 ∧ 2*(b*r^2+d*s^2) = X := by
  by_cases e : d = b
  · refine ⟨√(1/2),0,?_,?_⟩ <;> rw [Real.sq_sqrt (by norm_num)] <;> linarith
  have db := lt_of_le_of_ne (lo.trans hi) e
  have p : 0 < 2*(b-d) := by linarith
  refine ⟨√((X-d)/(2*(b-d))),√((b-X)/(2*(b-d))),?_⟩
  rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr lo) p.le),
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hi) p.le)]
  have q : 0 < b-d := by linarith
  constructor <;> field_simp <;> ring

theorem realize {a b c d X : ℝ} (lo : d ≤ X) (hi : X ≤ b) :
    ∃ Q Z, Orthogonal Q ∧ X*(b+d-X)-4*Z^2 = b*d ∧
      orbit ![a,b,c,d] Q = mixed a c X (b+d-X) Z := by
  obtain ⟨r,s,e,h⟩ := mix lo hi
  let x : ℝ := √(1/2)
  have hx : x^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have y : 2*(b*s^2+d*r^2) = b+d-X := by
    linear_combination 2*(b+d)*e - h
  refine ⟨rotate x r s,(b-d)*r*s,orth hx e,?_,?_⟩
  · rw [← y,← h]
    linear_combination (4*b*d*(r^2+s^2+1/2))*e
  · rw [← y,← h]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [orbit,Matrix.mul_apply,Fin.sum_univ_succ,rotate,mixed,diagonal_apply] <;>
      first | ring1 | linear_combination a*hx | linear_combination -a*hx |
        linear_combination c*hx | linear_combination -c*hx

def good (M : Mat) (T H : ℝ) (i j : Idx) :=
  (block M i j).det*T ≤ H * trace (block M i j)

theorem blocks {p a b c d X Z : ℝ} (hs : 0 ≤ sum4 a b c d) (e : X*(b+d-X)-4*Z^2 = b*d)
    (h1 : a*X*sum4 a b c d ≤ p*pairs a b c d*(a+X))
    (h2 : c*(b+d-X)*sum4 a b c d ≤ p*pairs a b c d*(c+(b+d-X)))
    (h3 : (1-2*p)*pairs a b c d ≤ a*X+c*(b+d-X)) :
    let M := mixed a c X (b+d-X) Z
    let g := good M (sum4 a b c d) (p*pairs a b c d)
    (g 0 1 ∧ g 2 3) ∧ (g 0 2 ∧ g 1 3) ∧ (g 0 3 ∧ g 1 2) := by
  have cross : (a+X)*(c+(b+d-X))-4*Z^2 ≤ 2*p*pairs a b c d := by
    unfold pairs at *
    linarith only [e,h3]
  have m := mul_le_mul_of_nonneg_right cross hs
  simp only [good,trace_fin_two,det_fin_two,block]
  norm_num [mixed,pick]
  unfold sum4 at *
  repeat' first | constructor | linarith only [h1,h2,m]

end TR03
