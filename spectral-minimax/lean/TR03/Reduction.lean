module
public import TR03.Normalize
@[expose] public section
noncomputable section
namespace TR03
open Matrix Finset
variable {v μ : ℕ → ℝ} {m k n : ℕ} {C : ℝ}

/-- The only non-elementary input to the transfer. -/
def window (m : ℕ) (C : ℝ) :=
  ∀ k : ℕ, 3*m ≤ k → k < 7*m → ∀ v : ℕ → ℝ, (∀ i, 0 < v i) →
    Y k m v ≤ C*√(m:ℝ)*X k m (pre v (k+m))

theorem base_case (cw : window m C) (cp : 0 ≤ C)
    (hp : ∀ i, 0 < μ i) (mp : 0 < m) (lo : 4*m ≤ n) (hi : n < 8*m)
    (norm : es μ (range n) m ≤ es μ (range n) (m-1)) :
    hasBound μ m n (2*C*√(m:ℝ)) := by
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ n)
  rw [Nat.add_comm] at hl
  subst n
  let v := fun i => (μ i)⁻¹
  have pv (i) : 0 < v i := inv_pos.mpr (hp i)
  have ps (i) : 0 < pre v (l+m) i := pv _
  have h := cw l (by omega) (by omega) v pv
  have small : (l:ℝ)+1 ≤ Y l m v := by
    unfold Y
    rw [le_div_iff₀ (es_pos pv (by simp))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [recip_es pv (show l+m=l+m from rfl),
        recip_es pv (show l+1+(m-1)=l+m by omega)]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => (pv i).le)
    simpa only [v,inv_inv] using norm
  obtain ⟨Q,ho,e⟩ := (maximumX (k := l) (m := m) ps).1
  rw [e] at h
  have p : 0 < (l:ℝ)+1 := by positivity
  refine ⟨C*√(m:ℝ)/((l:ℝ)+1), by positivity, ⟨Q,ho,?_⟩,?_⟩
  · intro f hf
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
      (rest (finSumFinEquiv : Indexing l m)) f (injT _) hf
    let e' : Indexing l m := finSumFinEquiv.trans σ
    have eF : rest e' = f := funext hσ
    have L : optimum l m (gram (pre v (l+m)) Q) ≤ loss (gram (pre v (l+m)) Q) e' :=
      inf'_le _ (mem_univ e')
    have inv : (gram (pre v (l+m)) Q)⁻¹ = gram (pre μ (l+m)) Q := by
      rw [precision ps ho]
      simp [pre,v]
      rfl
    rw [general_schur (gpd ps ho),inv,eF] at L
    unfold low
    rw [div_mul_eq_mul_div,le_div_iff₀ p,one_mul]
    exact (small.trans h).trans (mul_le_mul_of_nonneg_left L (by positivity))
  · rw [← mul_div_assoc,div_le_iff₀ p]
    have le : ((l+m : ℕ):ℝ)+1 ≤ 2*((l:ℝ)+1) := by
      exact_mod_cast (show l+m+1 ≤ 2*(l+1) by omega)
    linarith only [mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ C*√(m:ℝ))]

theorem actual_cost (mp : 0 < m) (hv : ∀ i, 0 < v i) {z : ℝ}
    (hardness : hard m (pre (fun i => level v k m * (v i)⁻¹) (k+m)) z)
    (le : ((k:ℝ)+1)*z ≤ C) :
    ∃ Q : Sq (Fin (k+m)), Q*Qᵀ = 1 ∧
      ∀ e : Indexing k m, Y k m v ≤ C * loss (gram (pre v (k+m)) Q) e := by
  obtain ⟨Q,ho,h⟩ := hardness
  refine ⟨Q,ho,?_⟩
  intro e
  let A := gram (pre v (k+m)) Q
  have p : A.PosDef := gpd (fun i => hv _) ho
  let B := A⁻¹.submatrix (rest e) (rest e)
  have bp : B.PosDef := p.inv.submatrix (injT e)
  let t := level v k m
  have tp : 0 < t := (normalize hv mp k).1
  have eq : gram (pre (fun i => t*(v i)⁻¹) (k+m)) Q = t • A⁻¹ := by
    unfold A
    rw [precision (v := pre v (k+m)) (fun i => hv _) ho]
    change gram (t • (fun i => (pre v (k+m) i)⁻¹)) Q = _
    rw [gram,diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]
    rfl
  have g := h (rest e) (injT e)
  unfold low at g
  rw [eq,submatrix_smul,Pi.smul_apply,Pi.smul_apply] at g
  change 1 ≤ z * trace (t • B)⁻¹ at g
  let _ : Invertible t := invertibleOfNonzero tp.ne'
  rw [Matrix.inv_smul B t ((isUnit_iff_isUnit_det _).mp bp.isUnit),
      trace_smul,smul_eq_mul,invOf_eq_inv] at g
  have lt : t ≤ z * trace B⁻¹ := by
    rw [show z*(t⁻¹*trace B⁻¹) = z*trace B⁻¹/t by ring,le_div_iff₀ tp,one_mul] at g
    exact g
  rw [general_schur p,Y,mul_div_assoc]
  change ((k:ℝ)+1)*t ≤ C*trace B⁻¹
  linarith only [mul_le_mul_of_nonneg_right le bp.inv.posSemidef.trace_nonneg,
    mul_le_mul_of_nonneg_left lt (by positivity : 0 ≤ (k:ℝ)+1)]

theorem actual (mp : 0 < m) (hv : ∀ i, 0 < v i)
    (hardness : hasBound (fun i => level v k m * (v i)⁻¹) m (k+m) C) :
    ∃ Q : Sq (Fin (k+m)), Q*Qᵀ = 1 ∧
      ∀ e : Indexing k m, Y k m v ≤ C * loss (gram (pre v (k+m)) Q) e := by
  obtain ⟨z,zn,⟨Q,ho,h⟩,c⟩ := hardness
  have L : (k:ℝ)+1 ≤ ((k+m:ℕ):ℝ)+1 := by simp
  have le := (mul_le_mul_of_nonneg_right L zn).trans c
  exact actual_cost mp hv ⟨Q,ho,h⟩ le

/-- Uniform over every positive spectrum. No rank truncation or spectral limit. -/
theorem transfer_all (cw : window m C) (cp : 0 ≤ C)
    (mp : 0 < m) (km : 3*m ≤ k) (hv : ∀ i, 0 < v i) :
    ∃ Q : Sq (Fin (k+m)), Q*Qᵀ = 1 ∧ ∀ e : Indexing k m,
      Y k m v ≤ (2*C+24)*√(m:ℝ)*loss (gram (pre v (k+m)) Q) e := by
  let u := fun i => level v k m*(v i)⁻¹
  obtain ⟨tp,hn⟩ := normalize hv mp k
  have up (i) : 0 < u i := mul_pos tp (inv_pos.mpr (hv i))
  obtain ⟨μ,e,hp,hm,re,esame⟩ := ordered_ext up (k+m) (by omega)
  have h : es μ (range (k+m)) m ≤ es μ (range (k+m)) (m-1) := by
    rw [esame,esame]
    exact hn.le
  obtain ⟨z,hz,hh,hb⟩ := complement (show 0 ≤ 2*C by positivity) hp hm mp
    (by omega : 4*m ≤ k+m) h (fun _ a b _ h' => base_case cw cp hp mp a b h')
  rw [re] at hh
  exact actual mp hv ⟨z,hz,transport e hh,hb⟩

theorem xpos (k : ℕ) (mp : 0 < m) (hv : ∀ i, 0 < v i) :
    0 < X k m (pre v (k+m)) := by
  let _ : NeZero m := ⟨mp.ne'⟩
  have pv (i) : 0 < pre v (k+m) i := hv _
  obtain ⟨Q,ho,h⟩ := (maximumX (k := k) (m := m) pv).1
  rw [h,optimum]
  obtain ⟨e,_,he⟩ := exists_mem_eq_inf' (exists_index k m) (loss (gram (pre v (k+m)) Q))
  rw [he,general_schur (gpd pv ho)]
  exact (((gpd pv ho).inv.submatrix (injT e)).inv).trace_pos

theorem transfer_R (cw : window m C) (cp : 0 ≤ C) (mp : 0 < m) (km : 3*m ≤ k) :
    R k m ≤ (2*C+24)*√(m:ℝ) := by
  apply csSup_le
  · exact ⟨_,fun _ => 1,fun _ => one_pos,rfl⟩
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨Q,ho,h⟩ := transfer_all cw cp mp km hv
  apply (div_le_iff₀ (xpos k mp hv)).mpr
  have pv (i) : 0 < pre v (k+m) i := hv _
  have le : optimum k m (gram (pre v (k+m)) Q) ≤ X k m (pre v (k+m)) :=
    (maximumX pv).2 ⟨Q,ho,rfl⟩
  obtain ⟨e,_,he⟩ := exists_mem_eq_inf' (exists_index k m) (loss (gram (pre v (k+m)) Q))
  unfold optimum at le
  rw [he] at le
  exact (h e).trans (mul_le_mul_of_nonneg_left le (by positivity))

end TR03
