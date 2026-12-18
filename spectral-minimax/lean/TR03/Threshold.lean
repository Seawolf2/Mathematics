module
public import TR03.Certificates

@[expose] public section
noncomputable section
namespace TR03
open Filter Topology

def sum4 (a b c d : ℝ) := a+b+c+d
def pairs (a b c d : ℝ) := a*(b+c+d)+b*(c+d)+c*d

theorem ppos : 0 < rootP := by linarith [facts.1]

/-- A simultaneous threshold for the two within-pair costs and four cross costs. -/
theorem threshold {a b c d : ℝ} (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (dp : 0 < d) :
    ∃ p : ℝ, 0 < p ∧ p < rootP ∧ ∃ X : ℝ, d ≤ X ∧ X ≤ b ∧
      a*X*sum4 a b c d ≤ p*pairs a b c d*(a+X) ∧
      c*(b+d-X)*sum4 a b c d ≤ p*pairs a b c d*(c+(b+d-X)) ∧
      (1-2*p)*pairs a b c d ≤ a*X+c*(b+d-X) := by
  let T := sum4 a b c d
  let E := pairs a b c d
  let H := rootP*E
  let D := a*T-H
  obtain ⟨l,r,e⟩ := facts
  have l' : 0 < 1000*rootP-381 := by linarith
  have r' : 0 < 382-1000*rootP := by linarith
  have h₀ := cert0 (a-b) (b-c) (c-d) d rootP (sub_nonneg.mpr ab)
    (sub_nonneg.mpr bc) (sub_nonneg.mpr cd) dp l' r' e
  have h₁ := cert1 (a-b) (b-c) (c-d) d rootP (sub_nonneg.mpr ab)
    (sub_nonneg.mpr bc) (sub_nonneg.mpr cd) dp l' r' e
  have h₂ := cert2 (a-b) (b-c) (c-d) d rootP (sub_nonneg.mpr ab)
    (sub_nonneg.mpr bc) (sub_nonneg.mpr cd) dp l' r' e
  have h₃ := cert3 (a-b) (b-c) (c-d) d rootP (sub_nonneg.mpr ab)
    (sub_nonneg.mpr bc) (sub_nonneg.mpr cd) dp l' r' e
  have h₄ := cert4 (a-b) (b-c) (c-d) d rootP (sub_nonneg.mpr ab)
    (sub_nonneg.mpr bc) (sub_nonneg.mpr cd) dp l' r' e
  have h₅ := cert5 (a-b) (b-c) (c-d) d rootP (sub_nonneg.mpr ab)
    (sub_nonneg.mpr bc) (sub_nonneg.mpr cd) dp l' r' e
  have aa : a-b+(b-c)+(c-d)+d = a := by ring
  have bb : b-c+(c-d)+d = b := by ring
  simp only [aa,bb,sub_add_cancel] at h₀ h₁ h₂ h₃ h₄ h₅
  change 0 < D at h₀
  change 0 < a*H-d*D at h₁
  change 0 < H*(c+d)-c*d*T at h₂
  change 0 < (H-c*T)*((b+d)*D-a*H)+H*c*D at h₃
  change 0 < (a-c)*a*H+(c*(b+d)-(1-2*rootP)*E)*D at h₄
  change 0 < a*b+c*d-(1-2*rootP)*E at h₅

  have keep (f : ℝ → ℝ) (cf : Continuous f) (h : 0 < f rootP) :
      ∀ᶠ x in 𝓝 rootP, 0 < f x :=
    continuousAt_const.eventually_lt cf.continuousAt h
  have near : ∀ᶠ p in 𝓝 rootP, 0 < p ∧
      0 < a*T-p*E ∧
      0 < a*(p*E)-d*(a*T-p*E) ∧
      0 < p*E*(c+d)-c*d*T ∧
      0 < (p*E-c*T)*((b+d)*(a*T-p*E)-a*(p*E))+p*E*c*(a*T-p*E) ∧
      0 < (a-c)*a*(p*E)+(c*(b+d)-(1-2*p)*E)*(a*T-p*E) ∧
      0 < a*b+c*d-(1-2*p)*E := by
    filter_upwards [lt_mem_nhds ppos,
      keep (fun p => a*T-p*E) (by fun_prop) h₀,
      keep (fun p => a*(p*E)-d*(a*T-p*E)) (by fun_prop) h₁,
      keep (fun p => p*E*(c+d)-c*d*T) (by fun_prop) h₂,
      keep (fun p => (p*E-c*T)*((b+d)*(a*T-p*E)-a*(p*E))+p*E*c*(a*T-p*E)) (by fun_prop) h₃,
      keep (fun p => (a-c)*a*(p*E)+(c*(b+d)-(1-2*p)*E)*(a*T-p*E)) (by fun_prop) h₄,
      keep (fun p => a*b+c*d-(1-2*p)*E) (by fun_prop) h₅]
    with p hp a0 a1 a2 a3 a4 a5 using ⟨hp,a0,a1,a2,a3,a4,a5⟩
  obtain ⟨p,lt,hp,i0,i1,i2,i3,i4,i5⟩ := ((frequently_lt_nhds rootP).and_eventually near).exists
  refine ⟨p,hp,lt,?_⟩
  clear h₀ h₁ h₂ h₃ h₄ h₅ D H
  let H := p*E
  let D := a*T-H
  have h₀ : 0 < D := i0
  have h₁ : 0 ≤ a*H-d*D := i1.le
  have h₂ : 0 ≤ H*(c+d)-c*d*T := i2.le
  have h₃ : 0 ≤ (H-c*T)*((b+d)*D-a*H)+H*c*D := i3.le
  have h₄ : 0 ≤ (a-c)*a*H+(c*(b+d)-(1-2*p)*E)*D := i4.le
  have h₅ : 0 ≤ a*b+c*d-(1-2*p)*E := i5.le
  by_cases cap : b*D ≤ a*H
  · refine ⟨b,cd.trans bc,le_rfl,?_,?_,?_⟩
    · change a*b*T ≤ H*(a+b)
      unfold D at cap
      linarith only [cap]
    · change c*(b+d-b)*T ≤ H*(c+(b+d-b))
      linarith only [h₂]
    · change (1-2*p)*E ≤ a*b+c*(b+d-b)
      linarith only [h₅]
  · refine ⟨a*H/D,(le_div_iff₀ h₀).mpr (by linarith only [h₁]),
      (div_le_iff₀ h₀).mpr (le_of_not_ge cap),?_,?_,?_⟩
    · change a*(a*H/D)*T ≤ H*(a+a*H/D)
      field_simp
      unfold D
      exact le_of_eq (by ring)
    · change c*(b+d-a*H/D)*T ≤ H*(c+(b+d-a*H/D))
      field_simp
      linarith only [h₃]
    · change (1-2*p)*E ≤ a*(a*H/D)+c*(b+d-a*H/D)
      field_simp
      linarith only [h₄]

end TR03
