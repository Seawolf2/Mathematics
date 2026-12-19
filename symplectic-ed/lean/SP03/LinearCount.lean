module
public import SP03.Planes
public import SP03.Reduction

/-! Exact transverse *linear* critical count for all split regular data. -/
@[expose] public section
open Matrix
namespace SP03
variable {m : ℕ} {F : Type} [Field F] [CharZero F] {U X K R T : Mat m F}

def linearCrit (U X : Mat m F) :=
  Sp X ∧ ∀ H, lie H → pairing U (X * H) = 0

theorem linear_normal : linearCrit U X ↔ Sp X ∧ ∃! S, skew S ∧ U = std m F * X * S := by
  simpa [critical,linearCrit] using (normal_iff (X:=X) (U:=X+U))

theorem linear_right (h : linearCrit U X) (sp : Sp T) (inv : T*Rᵀ = 1) :
    linearCrit (U*R) (X*T) := by
  obtain ⟨x,K,⟨k,u⟩,_⟩ := linear_normal.mp h
  have xt : Sp (X*T) := by
    rw [Sp, transpose_mul, Matrix.mul_assoc Tᵀ, Matrix.mul_assoc Tᵀ,
      ← Matrix.mul_assoc (Xᵀ * std m F), show Xᵀ * std m F * X = _ from x]
    rw [← Matrix.mul_assoc]
    exact sp
  have kr : skew (Rᵀ*K*R) := by simp [skew, show Kᵀ = _ from k, Matrix.mul_assoc]
  have eq : U*R = std m F * (X*T) * (Rᵀ*K*R) := by
    rw [u, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ T Rᵀ,
      inv, mul_one]
  refine linear_normal.mpr ⟨xt, Rᵀ*K*R, ⟨kr,eq⟩,?_⟩
  rintro S ⟨s,e⟩
  have a := multiplier_extract xt (congrArg (X*T + ·) e) s
  have b := multiplier_extract xt (congrArg (X*T + ·) eq) kr
  exact neg_injective (a.symm.trans b)

theorem change_basis (U : Mat m F) (sp : Sp T) (inv : T*Rᵀ = 1) :
    Nonempty ({X // linearCrit U X} ≃ {X // linearCrit (U*R) X}) := by
  have t := mul_eq_one_comm.mp inv
  have tt : R*Tᵀ = 1 := by simpa using congrArg Matrix.transpose inv
  have st : Sp Rᵀ := by
    have e := congrArg (fun A => (Rᵀ)ᵀ * A * Rᵀ) (show Tᵀ * std m F * T = _ from sp)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, inv,
      transpose_one, one_mul, Matrix.mul_assoc, inv, mul_one] at e
    exact e.symm
  refine ⟨⟨fun x => ⟨x.val*T, linear_right x.property sp inv⟩,fun y => ⟨y.val*Rᵀ,?_⟩,?_,?_⟩⟩
  · simpa only [Matrix.mul_assoc, tt, mul_one] using linear_right y.property st
      (show Rᵀ*(Tᵀ)ᵀ=1 by rw [transpose_transpose,t])
  · intro x
    apply Subtype.ext
    exact (Matrix.mul_assoc _ _ _).trans (by rw [inv,mul_one])
  · intro x
    apply Subtype.ext
    exact (Matrix.mul_assoc _ _ _).trans (by rw [t,mul_one])

theorem linear_count_diagonal (v : Fin m → F)
    (simple : Function.Injective fun i => v i ^ 2) (nz : ∀ i, v i ≠ 0)
    (unit : IsUnit U.det) (diag : -(std m F * gram U) = squareData v) :
    Nonempty ({X // linearCrit U X} ≃ Fin (2^m)) := by
  have f (A : Mat m F) (h : isPlaneRoot v A) :
      skew (-(std m F*A)) ∧ gram U = -((-(std m F*A))*std m F*(-(std m F*A))) := by
    constructor
    · simp [skew, h.1]
    · have e := congrArg (std m F * ·) (diag.trans h.2.symm)
      simp only [mul_neg, ← Matrix.mul_assoc, std_square, neg_mul, one_mul, neg_neg] at e
      rw [e, neg_mul, neg_mul_neg, Matrix.mul_assoc _ (std m F) (std m F * A),
        ← Matrix.mul_assoc (std m F) (std m F) A, std_square, neg_mul, one_mul, mul_neg, neg_neg]
  have ku (S : Mat m F) (g : gram U = -(S * std m F * S)) : IsUnit S.det := by
    have u : IsUnit (gram U).det := by
      have j : IsUnit (std m F).det := by
        rw [std, det_neg]
        exact (isUnit_one.neg.pow _).mul (Matrix.isUnit_det_J _ _)
      simpa only [gram, det_mul, det_transpose] using (unit.mul j).mul unit
    rw [g, det_neg, det_mul] at u
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right u)
  let Φ : {A // isPlaneRoot v A} → {X // linearCrit U X} := fun a =>
    let S := -(std m F*a.val)
    have k := f a.val a.property
    have z := (linear_reconstruction (U:=U) (X:=-(std m F * U * S⁻¹))
      (ku S k.2) k.1).mpr ⟨k.2,rfl⟩
    ⟨_, linear_normal.mpr ⟨z.1,S,⟨k.1,z.2⟩,by
      rintro L ⟨l,e⟩
      have c := multiplier_extract z.1 (congrArg (_ + ·) e) l
      have d := multiplier_extract z.1 (congrArg (_ + ·) z.2) k.1
      exact neg_injective (c.symm.trans d)⟩⟩
  have eqn (a : {A // isPlaneRoot v A}) :
      U = std m F * (Φ a).val * (-(std m F*a.val)) := by
    obtain ⟨k,g⟩ := f _ a.property
    exact ((linear_reconstruction (ku _ g) k).mpr ⟨g,rfl⟩).2
  have inj : Function.Injective Φ := by
    intro a b e
    have h := (linear_normal.mp (Φ b).property).2
    have c := eqn a
    rw [e] at c
    have g := h.unique ⟨(f _ a.property).1,c⟩ ⟨(f _ b.property).1,eqn b⟩
    apply Subtype.ext
    simpa [← Matrix.mul_assoc] using congrArg (std m F * ·) g
  have sur : Function.Surjective Φ := by
    rintro ⟨X,h⟩
    obtain ⟨x,S,⟨k,e⟩,_⟩ := linear_normal.mp h
    have s : IsUnit S.det := by
      rw [e,det_mul] at unit
      exact isUnit_of_mul_isUnit_right unit
    obtain ⟨g,re⟩ := (linear_reconstruction s k).mp ⟨x,e⟩
    have r : isPlaneRoot v (std m F*S) := by
      constructor
      · simp [show Sᵀ = _ from k, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc, std_square,neg_mul,one_mul]
      · rw [← diag,g,mul_neg,neg_neg]
        simp only [Matrix.mul_assoc]
    refine ⟨⟨_,r⟩,Subtype.ext ?_⟩
    change -(std m F * U * (-(std m F*(std m F*S)))⁻¹) = X
    rw [← Matrix.mul_assoc (std m F) (std m F),std_square,neg_mul,one_mul,neg_neg]
    exact re.symm
  obtain ⟨c⟩ := plane_count v simple nz
  exact ⟨(Equiv.ofBijective Φ ⟨inj,sur⟩).symm.trans c⟩

/-- Count on the original symplectic group assuming a regular symplectic
eigenbasis is supplied for the alternating Gram pencil. -/
theorem transverse_count (v : Fin m → F)
    (simple : Function.Injective fun i => v i ^ 2) (nz : ∀ i, v i ≠ 0)
    (sp : Sp T) (inv : T*Rᵀ=1) (unit : IsUnit (U*R).det)
    (diag : -(std m F * gram (U*R)) = squareData v) :
    Nonempty ({X // linearCrit U X} ≃ Fin (2^m)) := by
  obtain ⟨a⟩ := change_basis U sp inv
  obtain ⟨b⟩ := linear_count_diagonal v simple nz unit diag
  exact ⟨a.trans b⟩
end SP03
