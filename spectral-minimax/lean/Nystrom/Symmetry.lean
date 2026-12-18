module
public import Nystrom.Witness
public import Nystrom.Rigidity
@[expose] public section
noncomputable section
namespace Nystrom
open Matrix

abbrev Relabel := Equiv.Perm Idx

def minors (Q : Mat) (e : Relabel) : Mat :=
  Matrix.of fun i j => w Q (e i) (e j)

def Layout (t : ℝ) (X : Mat) :=
  a t * X 0 1 ^ 2 = d t ∧ X 2 3 = 0 ∧
  c t * X 0 2 ^ 2 = d t ∧ c t * X 1 3 ^ 2 = d t ∧
  c t * X 0 3 ^ 2 = d t ∧ c t * X 1 2 ^ 2 = d t

variable {t : ℝ} {Q : Mat}

private theorem layouts (ht : 1 < t) (ho : Orthogonal Q)
    (hm : best (kernel t Q) = sharp t) :
    ∃ e : Relabel, Layout t (minors Q e) := by
  have flip (i j : Idx) : w Q i j ^ 2 = w Q j i ^ 2 := by unfold w; ring
  have E {x y : ℝ} (he : EqualPair t x y) : c t*x^2 = d t ∧ c t*y^2 = d t :=
    ⟨he.2,by rw [← he.1]; exact he.2⟩
  have Z {x y : ℝ} (he : ZeroPair t x y) :
      (a t*x^2 = d t ∧ y = 0) ∨ (a t*y^2 = d t ∧ x = 0) := by
    rcases he with ⟨hx|hy,h⟩
    · exact Or.inr ⟨by simpa [hx] using h,hx⟩
    · exact Or.inl ⟨by simpa [hy] using h,hy⟩
  rcases (classification ht ho).mp hm with ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩
  · obtain ⟨u,v⟩ := E y
    obtain ⟨r,s⟩ := E z
    rcases Z x with ⟨p,q⟩|⟨p,q⟩
    · exact ⟨Equiv.refl _,p,q,u,v,r,s⟩
    · refine ⟨Equiv.ofBijective ![2,3,0,1] (Finite.injective_iff_bijective.mp ?_),p,q,?_,?_,?_,?_⟩
      · unfold Function.Injective; decide
      all_goals simp [minors,flip 2 0,flip 3 1,flip 2 1,flip 3 0,u,v,r,s]
  · obtain ⟨u,v⟩ := E x
    obtain ⟨r,s⟩ := E z
    rcases Z y with ⟨p,q⟩|⟨p,q⟩
    · refine ⟨Equiv.ofBijective ![0,2,1,3] (Finite.injective_iff_bijective.mp ?_),p,q,u,v,r,?_⟩
      · unfold Function.Injective; decide
      simpa [minors,flip 2 1] using s
    · refine ⟨Equiv.ofBijective ![1,3,0,2] (Finite.injective_iff_bijective.mp ?_),p,q,?_,?_,s,?_⟩
      · unfold Function.Injective; decide
      all_goals simp [minors,flip 1 0,flip 3 2,flip 3 0,u,v,r]
  · obtain ⟨u,v⟩ := E x
    obtain ⟨r,s⟩ := E y
    rcases Z z with ⟨p,q⟩|⟨p,q⟩
    · refine ⟨Equiv.ofBijective ![0,3,1,2] (Finite.injective_iff_bijective.mp ?_),p,q,u,?_,r,?_⟩
      · unfold Function.Injective; decide
      all_goals simp [minors,flip 3 2,flip 3 1,v,s]
    · refine ⟨Equiv.ofBijective ![1,2,0,3] (Finite.injective_iff_bijective.mp ?_),p,q,?_,v,s,?_⟩
      · unfold Function.Injective; decide
      all_goals simp [minors,flip 1 0,flip 2 0,u,r]

private theorem sign_match {x y : ℝ} (e : x^2 = y^2) :
    ∃ z : ℝ, z^2 = 1 ∧ x = z*y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
  · exact ⟨1,by norm_num,by rw [h,one_mul]⟩
  · exact ⟨-1,by norm_num,by rw [h]; ring⟩

private theorem relation {e : Relabel} (hl : Layout t (minors Q e)) :
    minors Q e 0 2 * minors Q e 1 3 = minors Q e 0 3 * minors Q e 1 2 := by
  have pl : minors Q e 0 1 * minors Q e 2 3 - minors Q e 0 2 * minors Q e 1 3 +
      minors Q e 0 3 * minors Q e 1 2 = 0 := by simp [minors,w]; ring
  rw [hl.2.1] at pl
  linarith

private theorem switch_signs {X Y : Mat} (ht : 1 < t)
    (hx : Layout t X) (hy : Layout t Y)
    (px : X 0 2 * X 1 3 = X 0 3 * X 1 2) (py : Y 0 2 * Y 1 3 = Y 0 3 * Y 1 2)
    (fx : ∀ i j, X i j = -X j i) (fy : ∀ i j, Y i j = -Y j i) :
    ∃ (o : ℝ) (s : Idx → ℝ), o^2 = 1 ∧ (∀ i, s i ^ 2 = 1) ∧
        ∀ i j, X i j = o*s i*s j*Y i j := by
  obtain ⟨ha,_,hc,hh,hd⟩ := params ht
  have dp : 0 < d t := pos_of_mul_pos_left (hd.symm ▸ mul_pos ha hc) hh.le
  obtain ⟨x,x0,xr,xs,xu,xv⟩ := hx
  obtain ⟨y,y0,yr,ys,yu,yv⟩ := hy
  obtain ⟨p,hp,ep⟩ := sign_match (mul_left_cancel₀ ha.ne' (x.trans y.symm))
  obtain ⟨r,hr,er⟩ := sign_match (mul_left_cancel₀ hc.ne' (xr.trans yr.symm))
  obtain ⟨u,hu,eu⟩ := sign_match (mul_left_cancel₀ hc.ne' (xu.trans yu.symm))
  obtain ⟨v,hv,ev⟩ := sign_match (mul_left_cancel₀ hc.ne' (xv.trans yv.symm))
  have es : X 1 3 = r*u*v*Y 1 3 := by
    have nz : X 0 2 ≠ 0 := by intro h; rw [h] at xr; nlinarith
    apply mul_left_cancel₀ nz
    rw [px,er,eu,ev]
    calc
      _ = r^2 * u * v * (Y 0 2 * Y 1 3) := by rw [hr,py]; ring
      _ = _ := by ring
  let o := p*r*v
  let s : Idx → ℝ := ![1,r*v,o*r,o*u]
  have oo : o^2 = 1 := by simp [o,mul_pow,hp,hr,hv]
  have ss (i : Idx) : s i ^ 2 = 1 := by
    fin_cases i <;> simp [s,mul_pow,oo,hr,hv,hu]
  refine ⟨o,s,oo,ss,?_⟩
  have pv : o*(r*v) = p := by
    calc
      _ = p*r^2*v^2 := by unfold o; ring
      _ = p := by rw [hr,hv]; ring
  have upper' (i j : Idx) (lt : i < j) : X i j = o*s i*s j*Y i j := by
    fin_cases i <;> fin_cases j <;> norm_num at lt <;> norm_num [s]
    · rw [pv,ep]
    · rw [er,← mul_assoc,← pow_two,oo,one_mul]
    · rw [eu,← mul_assoc,← pow_two,oo,one_mul]
    · rw [ev]
      calc
        _ = o^2*r^2*v*Y 1 2 := by rw [oo,hr]; ring
        _ = _ := by ring
    · rw [es]
      calc
        _ = o^2*(r*u*v)*Y 1 3 := by rw [oo]; ring
        _ = _ := by ring
    · rw [x0,y0,mul_zero]
  intro i j
  rcases lt_trichotomy i j with l|l|l
  · exact upper' i j l
  · subst j
    have z : X i i = 0 := by linarith only [fx i i]
    have z' : Y i i = 0 := by linarith only [fy i i]
    rw [z,z',mul_zero]
  · rw [fx i j,fy i j,upper' j i l]
    ring

private theorem product (ho : Orthogonal Q) (e : Relabel) (i j : Idx) :
    projector Q (e i) (e j) = ∑ u, minors Q e i u * minors Q e j u := by
  change _ = ∑ u, w Q (e i) (e u) * w Q (e j) (e u)
  rw [Equiv.sum_comp e (fun u => w Q (e i) u * w Q (e j) u)]
  have r (u v : Idx) : ∑ j, Q u j * Q v j = (1 : Mat) u v := by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply] using
      congrArg (fun M : Mat => M u v) (show Q * Qᵀ = 1 from ho)
  have r2 := r 2 2
  have r3 := r 3 3
  have r23 := r 2 3
  norm_num [Matrix.one_apply, Fin.sum_univ_succ] at r2 r3 r23
  rw [entry]
  norm_num [Fin.sum_univ_succ,w]
  linear_combination -(Q 2 (e i)*Q 2 (e j)) * r3 - (Q 3 (e i)*Q 3 (e j)) * r2 +
    (Q 2 (e i)*Q 3 (e j) + Q 3 (e i)*Q 2 (e j))*r23

def SignedCopy (K L : Mat) := ∃ (e : Relabel) (s : Idx → ℝ),
  (∀ i, s i ^ 2 = 1) ∧ ∀ i j, K (e i) (e j) = s i * s j * L i j

theorem uniqueness (ht : 1 < t) (ho : Orthogonal Q) (hm : best (kernel t Q) = sharp t) :
    SignedCopy (kernel t Q) (kernel t (witness t)) := by
  obtain ⟨hW,hM⟩ := witness_spec ht
  obtain ⟨e,he⟩ := layouts ht ho hm
  obtain ⟨f,hf⟩ := layouts ht hW hM
  have flip (A : Mat) (g : Relabel) (i j : Idx) :
      minors A g i j = -minors A g j i := by simp [minors,w]
  obtain ⟨o,s,oo,ss,eq⟩ := switch_signs ht he hf (relation he) (relation hf)
    (flip Q e) (flip (witness t) f)
  have pp (i j : Idx) : projector Q (e i) (e j) =
      s i * s j * projector (witness t) (f i) (f j) := by
    rw [product ho,product hW,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [eq,eq]
    conv_rhs => lhs; rw [← one_mul (s i * s j),← oo,← one_mul (o^2),← ss u]
    ring
  refine ⟨f.symm.trans e,fun i => s (f.symm i),fun i => ss _,?_⟩
  intro i j
  obtain ⟨i,rfl⟩ := f.surjective i
  obtain ⟨j,rfl⟩ := f.surjective j
  rw [affine ho,affine hW]
  by_cases ij : i = j
  · subst j
    simp [pp,← pow_two,ss]
  · simp [pp,ij]
    ring

def Both (t : ℝ) (K : Mat) (i j k l : Idx) :=
  err K i j = sharp t ∧ err K k l = sharp t

def One (t : ℝ) (K : Mat) (i j k l : Idx) :=
  (err K i j = sharp t ∧ sharp t < err K k l) ∨
  (sharp t < err K i j ∧ err K k l = sharp t)

theorem five_ties (ht : 1 < t) (ho : Orthogonal Q) (hm : best (kernel t Q) = sharp t) :
    let K := kernel t Q
    (One t K 0 1 2 3 ∧ Both t K 0 2 1 3 ∧ Both t K 0 3 1 2) ∨
    (Both t K 0 1 2 3 ∧ One t K 0 2 1 3 ∧ Both t K 0 3 1 2) ∨
    (Both t K 0 1 2 3 ∧ Both t K 0 2 1 3 ∧ One t K 0 3 1 2) := by
  obtain ⟨ha,hb,hc,hh,hd⟩ := params ht
  have dp : 0 < d t := pos_of_mul_pos_left (hd.symm ▸ mul_pos ha hc) hh.le
  have tie {i j k l : Idx} (s : Split i j k l)
      (e : cost t (w Q i j) (w Q k l) = d t) : err (kernel t Q) i j = sharp t := by
    exact le_antisymm (le_of_not_gt (fun z => ((strict_test ht ho s).mp z).ne e))
      ((test ht ho s).mpr e.le)
  have both {i j k l : Idx} (s : Split i j k l)
      (e : EqualPair t (w Q i j) (w Q k l)) : Both t (kernel t Q) i j k l := by
    obtain ⟨e,h⟩ := e
    unfold c at h
    refine ⟨tie s ?_,tie s.swap ?_⟩ <;> unfold cost <;> rw [← e] <;> linarith only [h]
  have strict {x : ℝ} (e : a t * x^2 = d t) : b t * x^2 < d t := by
    have xp : 0 < x^2 := pos_of_mul_pos_right (e.symm ▸ dp) ha.le
    exact (mul_lt_mul_of_pos_right hb xp).trans_eq e
  have one {i j k l : Idx} (s : Split i j k l)
      (e : ZeroPair t (w Q i j) (w Q k l)) : One t (kernel t Q) i j k l := by
    rcases e with ⟨z|z,h⟩
    · simp [z] at h
      exact .inr ⟨(strict_test ht ho s).mpr (by simpa [cost,z] using strict h),
        tie s.swap (by simpa [cost,z] using h)⟩
    · simp [z] at h
      exact .inl ⟨tie s (by simpa [cost,z] using h),
        (strict_test ht ho s.swap).mpr (by simpa [cost,z] using strict h)⟩
  rcases (classification ht ho).mp hm with ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩
  · exact .inl ⟨one s01 x,both s02 y,both s03 z⟩
  · exact .inr (.inl ⟨both s01 x,one s02 y,both s03 z⟩)
  · exact .inr (.inr ⟨both s01 x,both s02 y,one s03 z⟩)

end Nystrom
