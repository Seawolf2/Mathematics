module
public import PF01.Graph

/-! Stereographic graph factors, using a pole in a coordinate-difference direction. -/
@[expose] public section
noncomputable section
open Finset Matrix
namespace PF01
variable {n k a b d : ℕ}

def centered (s : Slice n k) : Vec n := fun i => bits s.val i - k/(n:ℝ)
def rad (n k : ℕ) := Real.sqrt ((k:ℝ) - k^2/(n:ℝ))

theorem center_sum (s : Slice n k) (hn : 0 < n) : ∑ i, centered s i = 0 := by
  simp only [centered,sum_sub_distrib,sum_bits,s.property,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  field_simp; ring

theorem radius (hk : 0 < k) (kn : k < n) (hn : 3 ≤ n) :
    (rad n k)^2 = (k:ℝ) - k^2/(n:ℝ) ∧ (1:ℝ)/2 < (rad n k)^2 := by
  have a : (1:ℝ) ≤ k := by exact_mod_cast hk
  have b : (k:ℝ)+1 ≤ n := by exact_mod_cast kn
  have c : (3:ℝ) ≤ n := by exact_mod_cast hn
  have p : (0:ℝ) < n := by linarith
  have h : (1:ℝ)/2 < (k:ℝ) - k^2/(n:ℝ) := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  unfold rad
  rw [Real.sq_sqrt (by linarith : (0:ℝ) ≤ k - k^2/(n:ℝ))]
  exact ⟨rfl,h⟩

theorem center_inner (s t : Slice n k) (hk : 0 < k) (kn : k < n) (hn : 3 ≤ n) :
    (∑ i, centered s i * centered t i) = (rad n k)^2 - (k - meet n k k s t) := by
  have e : (∑ i, bits s.val i * bits t.val i) = meet n k k s t := by
    simp [bits,meet,← ite_and]; congr 1; ext; simp [and_comm]
  have h : (0:ℝ) < n := by positivity
  simp only [centered,sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,
    sum_bits,s.property,t.property,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    (radius hk kn hn).1,e]
  field_simp; ring

def tail1 (x : Vec (d+2)) := x (Fin.last d).castSucc
def tail2 (x : Vec (d+2)) := x (Fin.last (d+1))
def pole (x : Vec (d+2)) := (tail1 x - tail2 x) / Real.sqrt 2
def headV (x : Vec (d+2)) : Vec d := fun i => x i.castSucc.castSucc
def beta (d : ℕ) := (Real.sqrt (1+(d:ℝ)/2)-1)/d
def lat (x : Vec (d+2)) : Vec d :=
  fun i => headV x i + beta d * (∑ j, headV x j)

theorem beta_id (hd : 0 < d) : 2*beta d + (d:ℝ) * beta d ^ 2 = 1/2 := by
  have h := Real.sq_sqrt (show 0 ≤ 1+(d:ℝ)/2 by positivity)
  unfold beta
  rw [show 1+(d:ℝ)/2 = (2+d)/2 by ring] at h
  field_simp
  nlinarith

theorem latitude (x y : Vec (d+2)) (hd : 0 < d) (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) :
    (∑ i, lat x i * lat y i) = (∑ i, x i * y i) - pole x * pole y := by
  have q (v : Vec (d+2)) (hv : ∑ i, v i = 0) :
      (∑ i, headV v i) = -(tail1 v + tail2 v) := by
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,add_assoc] at hv
    exact eq_neg_of_add_eq_zero_left hv
  have e : (∑ i, x i * y i) = (∑ i, headV x i * headV y i) +
      tail1 x * tail1 y + tail2 x * tail2 y := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl
  have ep : pole x * pole y = (tail1 x - tail2 x)*(tail1 y - tail2 y)/2 := by
    rw [pole,pole,div_mul_div_comm,← sq,Real.sq_sqrt (by norm_num)]
  rw [e, ep]
  simp only [lat,add_mul,mul_add,sum_add_distrib,← sum_mul,← mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc
    _ = (∑ i, headV x i * headV y i) + (2*beta d + (d:ℝ) * beta d ^ 2) *
        (∑ i, headV x i) * (∑ i, headV y i) := by ring
    _ = _ := by rw [beta_id hd,q x hx,q y hy]; ring

def scale (s : Slice (d+2) k) := rad (d+2) k - pole (centered s)
def chart (s : Slice (d+2) k) : Vec d := fun i => lat (centered s) i / scale s

theorem scale_pos (s : Slice (d+2) k) (hd : 0 < d) (hk : 0 < k) (hn : k < d+2) :
    0 < scale s := by
  have ht : (pole (centered s))^2 ≤ (1:ℝ)/2 := by
    rw [pole,div_pow,Real.sq_sqrt (by norm_num)]
    unfold tail1 tail2 centered bits
    split_ifs <;> nlinarith
  have b := (radius hk hn (by omega)).2
  have g : 0 ≤ rad (d+2) k := Real.sqrt_nonneg _
  unfold scale; nlinarith

theorem chart_identity (s t : Slice (d+2) k) (hd : 0 < d) (hk : 0 < k) (hn : k < d+2) :
    scale s * (scale t / 2) * (∑ i, (chart s i - chart t i)^2) =
      k - meet (d+2) k k s t := by
  have eq (u v : Slice (d+2) k) :
      (∑ i, chart u i * chart v i) =
      ((rad (d+2) k)^2 - (k - meet (d+2) k k u v) - pole (centered u) * pole (centered v)) /
      (scale u * scale v) := by
    simp only [chart, div_mul_div_comm,← sum_div]
    rw [latitude _ _ hd (center_sum _ (by omega)) (center_sum _ (by omega)),
      center_inner _ _ hk hn (by omega)]
  have self (u : Slice (d+2) k) : meet (d+2) k k u u = k := by simp [meet,u.property]
  simp only [sub_sq, mul_assoc (2:ℝ), sq (chart _ _), sum_add_distrib, sum_sub_distrib,
    ← mul_sum, eq, self]
  have hs := scale_pos s hd hk hn
  have ht := scale_pos t hd hk hn
  field_simp
  unfold scale
  ring

theorem upper_meet (hd : 0 < d) (hk : 0 < k) (hn : k < d+2) (hsize : d ≤ a*b) :
    Feasible (meet (d+2) k (d+2-k)) (a+b) := by
  let comp := fun t : Slice (d+2) (d+2-k) => (⟨t.valᶜ, by
    rw [card_compl,Fintype.card_fin,t.property]; omega⟩ : Slice (d+2) k)
  have hpos : 0 < a+b := by by_contra! h; simp_all
  apply graph_bound _ scale (fun t => scale (comp t)/2) chart (fun t => chart (comp t))
    (fun i => (scale_pos i hd hk hn).le) (fun j => half_pos (scale_pos _ hd hk hn) |>.le) _ hsize hpos
  intro s t
  rw [chart_identity _ _ hd hk hn]
  have m : s.val ∩ (comp t).val = s.val \ t.val := by ext; simp [comp]
  have p := card_sdiff_add_card_inter s.val t.val
  rw [s.property] at p
  simp only [meet,of_apply,m]
  rw [sub_eq_iff_eq_add,add_comm,← Nat.cast_add,p]

theorem upper_problem (hn : 3 ≤ n) (hsize : n-2 ≤ a*b) : psdRank (problem n) ≤ a+b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  exact rank_le (upper_meet (by omega) (by omega) (by omega) (by omega))

end PF01
