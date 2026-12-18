module
public import Nystrom.Minors

@[expose] public section
noncomputable section
namespace Nystrom

def Pattern (t p q r s u v : ℝ) :=
  (ZeroPair t p q ∧ EqualPair t r s ∧ EqualPair t u v) ∨
  (EqualPair t p q ∧ ZeroPair t r s ∧ EqualPair t u v) ∨
  (EqualPair t p q ∧ EqualPair t r s ∧ ZeroPair t u v)

variable {t p q r s u v : ℝ} {Q : Mat}

private theorem feasible (ht : 1 < t) (e : ZeroPair t p q ∨ EqualPair t p q) :
    cost t p q ≤ d t ∧ cost t q p ≤ d t := by
  have hb := (params ht).2.1
  unfold cost
  rcases e with ⟨_,he⟩|⟨eq,he⟩
  · constructor <;> nlinarith only [he,mul_nonneg (sub_nonneg.mpr hb.le) (sq_nonneg p),
      mul_nonneg (sub_nonneg.mpr hb.le) (sq_nonneg q)]
  · unfold c at he
    rw [← eq]
    constructor <;> linarith only [he]

theorem pattern_iff (ht : 1 < t)
    (mass : p^2+q^2+r^2+s^2+u^2+v^2 = 1) (pl : p*q-r*s+u*v = 0) :
    ((cost t p q ≤ d t ∧ cost t q p ≤ d t) ∧
      (cost t r s ≤ d t ∧ cost t s r ≤ d t) ∧
      (cost t u v ≤ d t ∧ cost t v u ≤ d t)) ↔ Pattern t p q r s u v := by
  constructor
  · rintro ⟨⟨hp,hq⟩,⟨hr,hs⟩,hu,hv⟩
    obtain ⟨a1,a2,a3,e⟩ := tight ht mass pl hp hq hr hs hu hv
    obtain ⟨ha,_,hc,hh,hd⟩ := params ht
    have hd' : 0 < d t := by
      apply pos_of_mul_pos_left _ hh.le
      rw [hd]
      exact mul_pos ha hc
    unfold Pattern
    rcases shape ht hp hq a1 with ⟨x,hx⟩|⟨x,hx⟩ <;>
      rcases shape ht hr hs a2 with ⟨y,hy⟩|⟨y,hy⟩ <;>
      rcases shape ht hu hv a3 with ⟨z,hz⟩|⟨z,hz⟩ <;>
      first
      | exact Or.inl ⟨x,y,z⟩
      | exact Or.inr (Or.inl ⟨x,y,z⟩)
      | exact Or.inr (Or.inr ⟨x,y,z⟩)
      | linarith only [e,hx,hy,hz,hd']
  · intro hw
    have m : (ZeroPair t p q ∨ EqualPair t p q) ∧
        (ZeroPair t r s ∨ EqualPair t r s) ∧ (ZeroPair t u v ∨ EqualPair t u v) := by
      unfold Pattern at hw
      tauto
    exact ⟨feasible ht m.1,feasible ht m.2.1,feasible ht m.2.2⟩

theorem classification (ht : 1 < t) (ho : Orthogonal Q) :
    best (kernel t Q) = sharp t ↔
      Pattern t (w Q 0 1) (w Q 2 3) (w Q 0 2) (w Q 1 3) (w Q 0 3) (w Q 1 2) := by
  rw [le_antisymm_iff, and_iff_right (upper ht ho), best_iff, test ht ho s01,
    test ht ho s01.swap,test ht ho s02,test ht ho s02.swap,test ht ho s03,test ht ho s03.swap]
  exact pattern_iff ht (minor_data ho s01).1 (plucker Q)

end Nystrom
