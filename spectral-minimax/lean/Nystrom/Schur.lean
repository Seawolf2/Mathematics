module
public import Nystrom.Matrix

@[expose] public section
noncomputable section
namespace Nystrom
open Matrix

structure Split (i j k l : Idx) : Prop where
  left : i ≠ j
  right : k ≠ l
  apart : ∀ x y, pick i j x ≠ pick k l y
  sum : ∀ f : Idx → ℝ, ∑ n, f n = f i + f j + f k + f l

variable {i j k l : Idx} {K : Mat}

theorem Split.swap (s : Split i j k l) : Split k l i j :=
  ⟨s.right,s.left,fun x y => (s.apart y x).symm,fun f => by rw [s.sum]; ring⟩

theorem s01 : Split 0 1 2 3 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro f; simp [Fin.sum_univ_succ]; ring

theorem s02 : Split 0 2 1 3 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro f; simp [Fin.sum_univ_succ]; ring

theorem s03 : Split 0 3 1 2 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro f; simp [Fin.sum_univ_succ]; ring

theorem residual_cols (hk : K.PosDef) (hne : i ≠ j) :
    (K - approx K i j).submatrix id (pick i j) = 0 := by
  have u := (isUnit_iff_isUnit_det _).mp (block_pos hk hne).isUnit
  rw [approx,submatrix_sub,Pi.sub_apply,Pi.sub_apply,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id,
      submatrix_submatrix,Function.comp_id,Function.id_comp,Matrix.mul_assoc]
  unfold block at *
  rw [nonsing_inv_mul _ u,Matrix.mul_one,sub_self]

theorem residual_product (hk : K.PosDef) (s : Split i j k l) :
    ((K - approx K i j) * K⁻¹).submatrix (pick k l) (pick k l) = 1 := by
  have u := (isUnit_iff_isUnit_det _).mp hk.isUnit
  have zero : K.submatrix (pick i j) id * K⁻¹.submatrix id (pick k l) = 0 := by
    rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,mul_nonsing_inv K u]
    ext x y
    simp [s.apart]
  rw [Matrix.sub_mul, mul_nonsing_inv K u, submatrix_sub, Pi.sub_apply,Pi.sub_apply,
      submatrix_one _ (inj_pick s.right),approx,Matrix.mul_assoc,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  have e := Matrix.submatrix_mul (K.submatrix (pick i j) id) K⁻¹ id id (pick k l)
    Function.bijective_id
  rw [submatrix_id_id,zero] at e
  rw [e,Matrix.mul_zero,sub_zero]

theorem schur (hk : K.PosDef) (s : Split i j k l) :
    block (K - approx K i j) k l = (block K⁻¹ k l)⁻¹ ∧
    err K i j = trace (block K⁻¹ k l)⁻¹ := by
  let R := K - approx K i j
  have z (n : Idx) (x : Fin 2) : R n (pick i j x) = 0 :=
    congrArg (fun M => M n x) (residual_cols hk s.left)
  have zi (n : Idx) : R n i = 0 := z n 0
  have zj (n : Idx) : R n j = 0 := z n 1
  have e : block R k l = (block K⁻¹ k l)⁻¹ := by
    symm
    apply inv_eq_left_inv
    rw [← residual_product hk s]
    ext x y
    change (block R k l * block K⁻¹ k l) x y =
      (R * K⁻¹) (pick k l x) (pick k l y)
    rw [Matrix.mul_apply,Matrix.mul_apply,s.sum]
    simp [zi,zj,block,Fin.sum_univ_succ,pick]
  refine ⟨e,?_⟩
  rw [← e,trace_fin_two]
  change (∑ n, R n n) = R k k + R l l
  rw [s.sum,zi,zj,zero_add,zero_add]

end Nystrom
