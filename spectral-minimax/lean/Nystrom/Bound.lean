module
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Nystrom

def sharp (t : ℝ) := (3 * (t+1) + √((t+1)*(5*t-3))) / (t+3)
def volume (t : ℝ) := 6*t*(t+1)/(t^2+4*t+1)
def ratio (t : ℝ) := (3 * (t+1) + √((t+1)*(5*t-3))) * (t^2+4*t+1) /
  (6*t*(t+1)*(t+3))

def a (t : ℝ) := (t-1)*t*(sharp t-1)
def b (t : ℝ) := (t-1)*(t-sharp t)
def d (t : ℝ) := t*(t+1-sharp t)
def c (t : ℝ) := a t + b t
def h (t : ℝ) := 4*a t + c t

variable {t : ℝ}

theorem root (ht : 1 < t) :
    2 < sharp t ∧ (t+3)*(sharp t)^2 - 6*(t+1)*sharp t + 4*(t+1) = 0 := by
  have tp : 0 < t := by linarith
  have sq := Real.sq_sqrt (show 0 ≤ (t+1)*(5*t-3) by nlinarith)
  have sp := Real.sqrt_nonneg ((t+1)*(5*t-3))
  have s : 2 < √((t+1)*(5*t-3)) := by nlinarith
  unfold sharp
  constructor
  · exact (lt_div_iff₀ (by positivity : 0 < t+3)).mpr (by linarith)
  · field_simp
    rw [mul_comm t 5]
    linarith only [sq]

theorem params (ht : 1 < t) :
    0 < a t ∧ b t < a t ∧ 0 < c t ∧ 0 < h t ∧ d t * h t = a t * c t := by
  obtain ⟨hf,hq⟩ := root ht
  have ha : 0 < a t := by
    unfold a
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hb : b t < a t := by
    unfold a b
    rw [mul_assoc]
    apply mul_lt_mul_of_pos_left _ (by linarith)
    nlinarith
  have hc : 0 < c t := by
    have e : c t = (t-1)^2 * sharp t := by unfold c a b; ring
    rw [e]
    exact mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  refine ⟨ha, hb, hc, by unfold h; positivity, ?_⟩
  unfold h c d a b
  linear_combination -(t^2*(t-1)) * hq

theorem gap (ht : 1 < t) : sharp t < volume t := by
  obtain ⟨_,hb,hc,hh,eq⟩ := params ht
  have g : c t < 6 * d t := by
    apply lt_of_mul_lt_mul_right _ hh.le
    unfold h at *
    unfold c at *
    nlinarith only [eq, mul_pos (sub_pos.mpr hb) hc]
  unfold c a b d at g
  unfold volume
  apply (lt_div_iff₀ (by nlinarith : 0 < t^2+4*t+1)).mpr
  linarith

theorem ratio_exact (ht : 1 < t) : sharp t / volume t = ratio t ∧ ratio t < 1 := by
  have tp : 0 < t := by linarith
  have e : sharp t / volume t = ratio t := by
    unfold sharp volume ratio
    field_simp
  refine ⟨e, ?_⟩
  rw [← e, div_lt_one (by unfold volume; positivity)]
  exact gap ht

def cost (t p q : ℝ) := a t*p^2 + b t*q^2

private theorem pair_bound {p q : ℝ} (ht : 1 < t)
    (hp : cost t p q ≤ d t) (hq : cost t q p ≤ d t) :
    a t*(p^2+q^2) ≤ d t + (a t-b t)*|p*q| ∧ c t*|p*q| ≤ d t := by
  obtain ⟨_,hb,hc,_⟩ := params ht
  unfold cost at *
  rw [abs_mul]
  constructor
  · rcases le_total |p| |q| with l|l
    · have m := mul_le_mul_of_nonneg_left l (abs_nonneg p)
      nlinarith only [hq, mul_le_mul_of_nonneg_left (show p^2 ≤ |p| * |q| by
        rw [← sq_abs p, pow_two]; exact m) (sub_nonneg.mpr hb.le)]
    · have m := mul_le_mul_of_nonneg_right l (abs_nonneg q)
      nlinarith only [hp, mul_le_mul_of_nonneg_left (show q^2 ≤ |p| * |q| by
        rw [← sq_abs q, pow_two]; exact m) (sub_nonneg.mpr hb.le)]
  · have aux : 2*|p| * |q| ≤ p^2+q^2 := by
      nlinarith only [sq_nonneg (|p|-|q|), sq_abs p, sq_abs q]
    have m := mul_le_mul_of_nonneg_left aux hc.le
    unfold c at *
    linarith

private theorem three {x y z C D : ℝ} (pl : x-y+z = 0)
    (hx : C*|x| ≤ D) (hy : C*|y| ≤ D) (hz : C*|z| ≤ D) :
    C*(|x|+|y|+|z|) ≤ 2*D := by
  have eq : |x|+|y|+|z| = 2*|x| ∨ |x|+|y|+|z| = 2*|y| ∨
      |x|+|y|+|z| = 2*|z| := by
    rcases le_total 0 x with ex|ex <;> rcases le_total 0 y with ey|ey <;>
      rcases le_total 0 z with ez|ez <;>
      simp only [abs_of_nonneg, abs_of_nonpos, ex, ey, ez] <;> grind
  rcases eq with e|e|e <;> rw [e] <;> linarith

theorem tight {p q r s u v : ℝ} (ht : 1 < t)
    (mass : p^2+q^2+r^2+s^2+u^2+v^2 = 1) (pl : p*q-r*s+u*v = 0)
    (hp : cost t p q ≤ d t) (hq : cost t q p ≤ d t)
    (hr : cost t r s ≤ d t) (hs : cost t s r ≤ d t)
    (hu : cost t u v ≤ d t) (hv : cost t v u ≤ d t) :
    a t*(p^2+q^2) = d t + (a t-b t)*|p*q| ∧
    a t*(r^2+s^2) = d t + (a t-b t)*|r*s| ∧
    a t*(u^2+v^2) = d t + (a t-b t)*|u*v| ∧
    c t*(|p*q|+|r*s|+|u*v|) = 2*d t := by
  obtain ⟨_,hb,hc,_,eq⟩ := params ht
  obtain ⟨x,x'⟩ := pair_bound ht hp hq
  obtain ⟨y,y'⟩ := pair_bound ht hr hs
  obtain ⟨z,z'⟩ := pair_bound ht hu hv
  have m := mul_le_mul_of_nonneg_left (three pl x' y' z') (sub_nonneg.mpr hb.le)
  have j : a t ≤ 3*d t + (a t-b t)*(|p*q|+|r*s|+|u*v|) := by
    linarith only [x,y,z,congrArg (fun w => a t*w) mass]
  have H : h t = 3*c t + 2*(a t-b t) := by unfold h c; ring
  rw [H] at eq
  have jj : a t = 3*d t + (a t-b t)*(|p*q|+|r*s|+|u*v|) := by
    apply le_antisymm j
    apply le_of_mul_le_mul_left _ hc
    linarith only [m,eq]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [x,y,z,jj,congrArg (fun w => a t*w) mass]
  · linarith only [x,y,z,jj,congrArg (fun w => a t*w) mass]
  · linarith only [x,y,z,jj,congrArg (fun w => a t*w) mass]
  · apply mul_left_cancel₀ (sub_pos.mpr hb).ne'
    linarith only [eq,congrArg (fun w => c t*w) jj]

def EqualPair (t p q : ℝ) := p^2 = q^2 ∧ c t * p^2 = d t
def ZeroPair (t p q : ℝ) := (p = 0 ∨ q = 0) ∧ a t * (p^2+q^2) = d t

private theorem ordered {p q : ℝ} (ht : 1 < t) (le : |q| ≤ |p|)
    (hp : cost t p q ≤ d t) (he : a t*(p^2+q^2) = d t + (a t-b t)*|p*q|) :
    cost t p q = d t ∧ (q = 0 ∨ |p| = |q|) := by
  have hb := (params ht).2.1
  have e : q^2 ≤ |p*q| := by
    rw [abs_mul,← sq_abs q,pow_two]
    exact mul_le_mul_of_nonneg_right le (abs_nonneg q)
  unfold cost at *
  have f : q^2 = |p*q| := by
    apply le_antisymm e
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hb)
    linarith
  constructor
  · rw [← f] at he
    linarith
  · rw [abs_mul,← sq_abs q,pow_two] at f
    by_cases hq : q = 0
    · exact Or.inl hq
    · exact Or.inr (mul_right_cancel₀ (abs_ne_zero.mpr hq) f.symm)

theorem shape {p q : ℝ} (ht : 1 < t) (hp : cost t p q ≤ d t) (hq : cost t q p ≤ d t)
    (he : a t*(p^2+q^2) = d t + (a t-b t)*|p*q|) :
    (ZeroPair t p q ∧ c t*|p*q| = 0) ∨ (EqualPair t p q ∧ c t*|p*q| = d t) := by
  have eq : (p = 0 ∨ q = 0) ∨ |p| = |q| := by
    rcases le_total |p| |q| with le|le
    · rw [add_comm (p^2),mul_comm p q] at he
      rcases (ordered ht le hq he).2 with z|f
      · exact .inl (.inl z)
      · exact .inr f.symm
    · rcases (ordered ht le hp he).2 with z|f
      · exact .inl (.inr z)
      · exact .inr f
  rcases eq with z|f
  · left
    have zero := mul_eq_zero.mpr z
    simp only [zero,abs_zero,mul_zero,add_zero] at he ⊢
    exact ⟨⟨z,he⟩,trivial⟩
  · right
    have pq : p^2 = q^2 := by rw [← sq_abs p,← sq_abs q,f]
    have m : |p*q| = p^2 := by rw [abs_mul,← f,← pow_two,sq_abs]
    rw [m,← pq] at he
    rw [m]
    unfold EqualPair c
    exact ⟨⟨pq,by linarith only [he]⟩, by linarith only [he]⟩

theorem obstruction {p q r s u v : ℝ} (ht : 1 < t)
    (mass : p^2+q^2+r^2+s^2+u^2+v^2 = 1) (pl : p*q-r*s+u*v = 0)
    (hp : cost t p q < d t) (hq : cost t q p < d t)
    (hr : cost t r s < d t) (hs : cost t s r < d t)
    (hu : cost t u v < d t) (hv : cost t v u < d t) : False := by
  have e := (tight ht mass pl hp.le hq.le hr.le hs.le hu.le hv.le).1
  rcases le_total |q| |p| with l|l
  · exact hp.ne (ordered ht l hp.le e).1
  · rw [add_comm (p^2),mul_comm p q] at e
    exact hq.ne (ordered ht l hq.le e).1

end Nystrom
