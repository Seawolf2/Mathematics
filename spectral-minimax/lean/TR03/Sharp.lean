module
public import TR03.Rotation
@[expose] public section
noncomputable section
namespace TR03
open Nystrom Matrix Filter Topology

theorem sorted_witness {v : Vec} (hv : pos v) (hm : Antitone (fun i => (v i)⁻¹)) :
    ∃ Q, Orthogonal Q ∧ 0 < best (orbit v Q) ∧ bench v < 3*rootP*best (orbit v Q) := by
  let a := (v 0)⁻¹
  let b := (v 1)⁻¹
  let c := (v 2)⁻¹
  let d := (v 3)⁻¹
  have ab : b ≤ a := hm (by decide : (0:Idx) ≤ 1)
  have bc : c ≤ b := hm (by decide : (1:Idx) ≤ 2)
  have cd : d ≤ c := hm (by decide : (2:Idx) ≤ 3)
  have dp : 0 < d := inv_pos.mpr (hv 3)
  have cp := dp.trans_le cd
  have bp := cp.trans_le bc
  have ap := bp.trans_le ab
  have tp : 0 < sum4 a b c d := by unfold sum4; positivity
  have ep : 0 < pairs a b c d := by unfold pairs; positivity
  obtain ⟨p,hp',lt,X,lo,hi,h1,h2,h3⟩ := threshold ab bc cd dp
  have hp := mul_pos hp' ep
  obtain ⟨Q,Z,ho,hz,he⟩ := realize (a := a) (c := c) lo hi
  have ve : (fun i => (v i)⁻¹) = ![a,b,c,d] := by funext i; fin_cases i <;> rfl
  have be : bench v = 3*sum4 a b c d / pairs a b c d := by
    rw [reciprocal hv,ve]
    norm_num [Fin.sum_univ_succ,sum4,pairs,e₂,six]
    ring
  have inv : (orbit v Q)⁻¹ = mixed a c X (b+d-X) Z := by rw [inverse hv ho,ve,he]
  have step {i j k l : Idx} (s : Split i j k l)
      (g : good (mixed a c X (b+d-X) Z) (sum4 a b c d) (p*pairs a b c d) k l) :
      sum4 a b c d / (p*pairs a b c d) ≤ err (orbit v Q) i j := by
    rw [invError hv ho s,div_le_div_iff₀ hp (block_pos (definite hv ho).inv s.right).det_pos, inv]
    simpa only [good,mul_comm] using g
  obtain ⟨⟨g1,g2⟩,⟨g3,g4⟩,g5,g6⟩ := blocks tp.le hz h1 h2 h3
  have m := best_iff.mpr ⟨⟨step s01 g2,step s01.swap g1⟩,⟨step s02 g4,step s02.swap g3⟩,
    step s03 g6,step s03.swap g5⟩
  refine ⟨Q,ho,lt_of_lt_of_le (div_pos tp hp) m,?_⟩
  apply lt_of_le_of_lt (b := 3*p*best (orbit v Q)) _
    (mul_lt_mul_of_pos_right (by linarith) (lt_of_lt_of_le (div_pos tp hp) m))
  rw [be,div_le_iff₀ ep]
  linarith only [(div_le_iff₀ hp).mp m]

theorem arbitrary {v : Vec} (hv : pos v) :
    ∃ Q, Orthogonal Q ∧ 0 < best (orbit v Q) ∧ bench v < 3*rootP*best (orbit v Q) := by
  let e := Tuple.sortDesc (fun i => (v i)⁻¹)
  obtain ⟨Q,ho,hp,h⟩ := sorted_witness (v := v ∘ e) (fun i => hv _) (Tuple.antitone_sortDesc (fun i => (v i)⁻¹))
  obtain ⟨U,hu,he⟩ := rearrange v e Q ho
  refine ⟨U,hu,?_⟩
  rw [he,← rebench hv e]
  exact ⟨hp,h⟩

theorem ratio_bound {v : Vec} (hv : pos v) : bench v / value v < 3*rootP := by
  obtain ⟨Q,ho,hp,h⟩ := arbitrary hv
  have ge : best (orbit v Q) ≤ value v := (attain hv).2 ⟨Q,ho,rfl⟩
  exact (div_lt_iff₀ (hp.trans_le ge)).mpr
    (h.trans_le (mul_le_mul_of_nonneg_left ge (by have := ppos; positivity)))

theorem family {t : ℝ} (ht : 1 < t) : (Nystrom.ratio t)⁻¹ ∈ ratios := by
  have hv : pos ![1,1,t,t] := by
    intro i
    fin_cases i <;> norm_num <;> linarith
  refine ⟨![1,1,t,t],hv,?_⟩
  have ef : value ![1,1,t,t] = sharp t := (maximum ht).csSup_eq
  rw [ef,bench,(elementary t).2.2,← (ratio_exact ht).1,inv_div]

theorem sharp42 : R42 = 6/(3+√5) := by
  have ub : ∀ x ∈ ratios, x ≤ 3*rootP := by
    rintro _ ⟨v,hv,rfl⟩
    exact (ratio_bound hv).le
  have bdd : BddAbove ratios := ⟨3*rootP,fun x hx => ub x hx⟩
  unfold R42
  apply le_antisymm
  · have e : 3*rootP = 6/(3+√5) := by
      rw [eq_div_iff (by positivity : (3:ℝ)+√5 ≠ 0)]
      unfold rootP
      linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    rw [← e]
    exact csSup_le ⟨_,family (show (1:ℝ) < 2 by norm_num)⟩ ub
  · have h := Nystrom.limit_infty.inv₀ (by positivity)
    rw [inv_div] at h
    apply le_of_tendsto h
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    exact le_csSup bdd (family ht)

end TR03
