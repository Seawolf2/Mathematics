module
public import RE03.Bounds
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Order.Group.Pointwise.Bounds
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
namespace RE03
open scoped Pointwise

@[reducible] def size (k : ℕ) : ℕ → ℕ
  | 0 => k
  | h+1 => size k h + size k h

theorem size_eq (k h : ℕ) : size k h = 2^h*k := by
  induction h with
  | zero => simp [size]
  | succ h ih => rw [size, ih, pow_succ]; ring

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n k h : ℕ}

def loss (A B : Mat n) : ℝ := ∑ i, ∑ j, (A i j - B i j)^2
def frob (A : Mat n) := Real.sqrt (loss A 0)

theorem loss_nonneg (A B : Mat n) : 0 ≤ loss A B :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem loss_zero {A B : Mat n} : loss A B = 0 ↔ A = B := by
  constructor
  · intro e
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ =>
      Finset.sum_nonneg (fun v _ => sq_nonneg (A u v - B u v)))).mp e i (Finset.mem_univ _)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ =>
      sq_nonneg (A i v - B i v))).mp hi j (Finset.mem_univ _)
    nlinarith [sq_nonneg (A i j - B i j)]
  · rintro rfl
    simp [loss]

def sub (A : Mat (n+n)) (i j : Bool) : Mat n :=
  A.submatrix (if i then Fin.natAdd n else Fin.castAdd n)
    (if j then Fin.natAdd n else Fin.castAdd n)

def assemble (U V W X : Mat n) : Mat (n+n) := Matrix.of
  (Fin.append (fun i => Fin.append (U i) (V i)) (fun i => Fin.append (W i) (X i)))

theorem recover_parts (U V W X : Mat n) :
    sub (assemble U V W X) false false = U ∧ sub (assemble U V W X) false true = V ∧
    sub (assemble U V W X) true false = W ∧ sub (assemble U V W X) true true = X := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> simp only [assemble, sub, Matrix.submatrix_apply, Matrix.of_apply, Bool.false_eq_true,
    ↓reduceIte, Fin.append_left, Fin.append_right]

theorem partition (A B : Mat (n+n)) :
    loss A B =
      loss (sub A false false) (sub B false false) + loss (sub A false true) (sub B false true)
      + (loss (sub A true false) (sub B true false) + loss (sub A true true) (sub B true true)) := by
  simp only [loss, Fin.sum_univ_add, Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

def Proper (k : ℕ) : (h : ℕ) → Mat (size k h) → Prop
  | 0, _ => True
  | h+1, A => Proper k h (sub A false false) ∧ (sub A false true).rank ≤ k ∧
      (sub A true false).rank ≤ k ∧ Proper k h (sub A true true)

def errors (A : Mat n) (P : Mat n → Prop) := {e : ℝ | ∃ B, P B ∧ loss A B = e}
def optSq (k h : ℕ) (A : Mat (size k h)) := sInf (errors A (Proper k h))
def opt (k h : ℕ) (A : Mat (size k h)) := Real.sqrt (optSq k h A)
def rankErrors (k : ℕ) (A : Mat n) := errors A (fun B => B.rank ≤ k)
def separate (k : ℕ) : (h : ℕ) → Mat (size k h) → ℝ
  | 0, _ => 0
  | h+1, A =>
    separate k h (sub A false false) + sInf (rankErrors k (sub A false true)) +
    (sInf (rankErrors k (sub A true false)) + separate k h (sub A true true))

theorem errorSet (A : Mat (size k (h+1))) :
    errors A (Proper k (h+1)) =
    errors (sub A false false) (Proper k h) + rankErrors k (sub A false true) +
    (rankErrors k (sub A true false) + errors (sub A true true) (Proper k h)) := by
  ext e
  constructor
  · rintro ⟨B,hB,rfl⟩
    rw [Proper] at hB
    erw [partition (n := size k h) A B]
    exact ⟨_, ⟨_, ⟨_, hB.1, rfl⟩, _, ⟨_, hB.2.1, rfl⟩, rfl⟩,
      _, ⟨_, ⟨_, hB.2.2.1, rfl⟩, _, ⟨_, hB.2.2.2, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨U,hu,rfl⟩, _, ⟨V,hv,rfl⟩, rfl⟩,
      _, ⟨_, ⟨W,hw,rfl⟩, _, ⟨X,hx,rfl⟩, rfl⟩, rfl⟩
    obtain ⟨a,b,c,d⟩ := recover_parts U V W X
    refine ⟨assemble U V W X, ?_, ?_⟩
    · erw [Proper, a,b,c,d]
      exact ⟨hu,hv,hw,hx⟩
    · erw [partition (n := size k h) A (assemble U V W X), a,b,c,d]

theorem bounded (A : Mat n) (P : Mat n → Prop) : BddBelow (errors A P) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨B,_,rfl⟩
  exact loss_nonneg A B

theorem rank_glb (k : ℕ) (A : Mat n) : IsGLB (rankErrors k A) (sInf (rankErrors k A)) :=
  isGLB_csInf ⟨_, 0, by simp, rfl⟩ (bounded A _)

theorem zero_proper (k h : ℕ) : Proper k h 0 := by
  induction h with
  | zero => trivial
  | succ h ih =>
    rw [Proper]
    have z : ∀ i j, sub (n := size k h) 0 i j = 0 := fun _ _ => rfl
    simp only [z, ih, Matrix.rank_zero, Nat.zero_le, and_self]

theorem separable (k h : ℕ) (A : Mat (size k h)) :
    IsGLB (errors A (Proper k h)) (separate k h A) := by
  induction h with
  | zero =>
    refine ⟨?_, ?_⟩
    · rintro _ ⟨B,_,rfl⟩
      exact loss_nonneg A B
    · intro z hz
      exact hz ⟨A, trivial, loss_zero.mpr rfl⟩
  | succ h ih =>
    rw [errorSet, separate]
    exact ((ih _).add (rank_glb k _)).add ((rank_glb k _).add (ih _))

theorem optimum_decomposition (k h : ℕ) (A : Mat (size k h)) :
    optSq k h A = separate k h A :=
  ((separable k h A).csInf_eq ⟨_, 0, zero_proper k h, rfl⟩)

theorem opt_nonneg (k h : ℕ) (A : Mat (size k h)) : 0 ≤ optSq k h A := by
  apply le_csInf (show (errors A (Proper k h)).Nonempty from ⟨_,0,zero_proper k h,rfl⟩)
  rintro _ ⟨B,_,rfl⟩
  exact loss_nonneg A B

theorem proper_loss {A B : Mat (size k h)} (hb : Proper k h B) :
    optSq k h A ≤ loss A B :=
  csInf_le (bounded A (Proper k h)) ⟨B,hb,rfl⟩

theorem exact_input {A : Mat (size k h)} (ha : Proper k h A) : optSq k h A = 0 :=
  le_antisymm ((proper_loss (A := A) ha).trans_eq (loss_zero.mpr rfl)) (opt_nonneg k h A)

end RE03
