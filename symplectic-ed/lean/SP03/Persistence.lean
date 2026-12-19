module
public import SP03.Count
public import SP03.Isolation
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Complex.Basic

/-! The generic lower-bound implication. Simple zeros at one datum persist
simultaneously into a nonempty principal Zariski open. -/
@[expose] public section
namespace SP03
open Filter Metric Topology

abbrev Coords (m : ℕ) := (Idx m × Idx m) → ℂ
variable {m d n : ℕ}

def matrixOf (x : Coords m) : ComplexMat m := Matrix.of fun i j => x (i,j)
theorem matrixOf_inj : Function.Injective (matrixOf (m:=m)) := by
  intro x y h
  funext ⟨i,j⟩
  exact congrArg (fun z : ComplexMat m => z i j) h

theorem generic_near (hd : GenericCount m d) (u : Coords m) {p : Coords m → Prop}
    (h : ∀ᶠ w in 𝓝 u, p w) :
    ∃ w, p w ∧ Nonempty ({X // critical (matrixOf w) X} ≃ Fin d) := by
  obtain ⟨f,⟨v,hv⟩,hf⟩ := hd
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp h
  let s := fun i => ball (u i) r
  have large : ∀ i, (s i).Infinite := fun i =>
    infinite_of_mem_nhds (u i) (ball_mem_nhds _ hr)
  by_contra hno
  have fz : f = 0 := by
    apply MvPolynomial.funext_set s large
    intro x hx
    rw [map_zero]
    by_contra neq
    exact hno ⟨x, hh ((dist_pi_lt_iff hr).mpr fun i => hx i trivial), hf (matrixOf x) neq⟩
  exact hv (by rw [fz, map_zero])

/-- The lifted system keeps the data as the first output. -/
def liftSystem (F : Coords m → Coords m → Coords m)
    (a : Coords m × Coords m) := (a.1, F a.1 a.2)

theorem persist_one {F : Coords m → Coords m → Coords m} {u x : Coords m}
    (hx : F u x = 0)
    {J : (Coords m × Coords m) →L[ℂ] (Coords m × Coords m)}
    (hj : HasStrictFDerivAt (liftSystem F) J (u,x))
    (surj : J.toLinearMap.range = ⊤) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ w in 𝓝 u, ∃ y ∈ closedBall x r, F w y = 0 := by
  have near : {a : Coords m × Coords m | a.2 ∈ closedBall x r} ∈ 𝓝 (u,x) :=
    (continuous_snd.tendsto (u,x)) (closedBall_mem_nhds _ hr)
  have hit := image_mem_map (m := liftSystem F) near
  rw [hj.map_nhds_eq_of_surj surj, liftSystem, hx] at hit
  have cont : Continuous (fun w : Coords m => (w, (0 : Coords m))) :=
    continuous_id.prodMk continuous_const
  filter_upwards [(cont.tendsto u).eventually_mem hit] with w hw
  obtain ⟨⟨a,y⟩,hy,he⟩ := hw
  change (a, F a y) = (w,0) at he
  obtain ⟨rfl,e⟩ := Prod.mk.inj he
  exact ⟨y,hy,e⟩

theorem simple_lower_bound (hd : GenericCount m d)
    (F : Coords m → Coords m → Coords m)
    (sound : ∀ w y, F w y = 0 → critical (matrixOf w) (matrixOf y))
    (u : Coords m) (x : Fin n → Coords m) (r : Fin n → ℝ)
    (hr : ∀ i, 0 < r i)
    (gap : ∀ i j, i ≠ j → r i + r j < dist (x i) (x j))
    (roots : ∀ i, F u (x i) = 0)
    (regular : ∀ i, ∃ J : (Coords m × Coords m) →L[ℂ] (Coords m × Coords m),
      HasStrictFDerivAt (liftSystem F) J (u,x i) ∧ J.toLinearMap.range = ⊤) :
    n ≤ d := by
  have simultaneous : ∀ᶠ w in 𝓝 u, ∀ i, ∃ y ∈ closedBall (x i) (r i), F w y = 0 := by
    apply eventually_all.mpr
    intro i
    obtain ⟨_,hj,hs⟩ := regular i
    exact persist_one (roots i) hj hs (hr i)
  obtain ⟨w, h, ⟨b⟩⟩ := generic_near hd u simultaneous
  choose y mem eq using h
  let f : Fin n → {X // critical (matrixOf w) X} :=
    fun i => ⟨matrixOf (y i), sound w (y i) (eq i)⟩
  have inj : Function.Injective f := fun _ _ e =>
    separated x y r mem gap (matrixOf_inj (congrArg Subtype.val e))
  simpa using Fintype.card_le_of_injective (b ∘ f) (b.injective.comp inj)

open Matrix

/-- A square encoding with one value for each input matrix entry.
The alternating and symmetric parts recover the two lists of quadrics. -/
noncomputable def fullSystem (u x : Coords m) : Coords m :=
  let X := matrixOf x
  let R := residual (matrixOf u) X
  let A := Xᵀ * std m ℂ * X - std m ℂ
  fun ij => (A + (R+Rᵀ)) ij.1 ij.2

theorem full_zero (u x : Coords m) :
    fullSystem u x = 0 ↔ critical (matrixOf u) (matrixOf x) := by
  rw [polynomial_system]
  let X := matrixOf x
  let A := Xᵀ * std m ℂ * X - std m ℂ
  let R := residual (matrixOf u) X
  have alt : Aᵀ = -A := by
    simp [A, transpose_mul, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
  constructor
  · intro h
    have e : A+(R+Rᵀ) = 0 := by
      ext i j
      exact congrFun h (i,j)
    have t := congrArg Matrix.transpose e
    rw [transpose_add, alt, transpose_add, transpose_transpose, transpose_zero, add_comm Rᵀ] at t
    have diff := add_right_cancel (e.trans t.symm)
    have z : A = 0 := by
      ext i j
      have hneg : A i j = -A i j := congrFun (congrFun diff i) j
      exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp hneg)
    rw [z,zero_add,add_comm] at e
    exact ⟨sub_eq_zero.mp z, eq_neg_of_add_eq_zero_left e⟩
  · rintro ⟨sp,h⟩
    have z : A = 0 := sub_eq_zero.mpr sp
    have e : A + (R+Rᵀ) = 0 := by rw [z, show Rᵀ = -R from h, add_neg_cancel, zero_add]
    funext i
    exact congrFun (congrFun e i.1) i.2

/-- A lower bound for the actual symplectic problem from regular roots
of the ordinary-transpose equations at one arbitrary complex datum. -/
theorem symplectic_lower_bound (hd : GenericCount m d)
    (u : Coords m) (x : Fin n → Coords m) (r : Fin n → ℝ)
    (hr : ∀ i, 0 < r i)
    (gap : ∀ i j, i ≠ j → r i + r j < dist (x i) (x j))
    (roots : ∀ i, fullSystem u (x i) = 0)
    (regular : ∀ i, ∃ J : (Coords m × Coords m) →L[ℂ] (Coords m × Coords m),
      HasStrictFDerivAt (liftSystem fullSystem) J (u,x i) ∧ J.toLinearMap.range = ⊤) :
    n ≤ d :=
  simple_lower_bound hd fullSystem (fun w y => (full_zero w y).mp) u x r hr gap roots regular

end SP03
