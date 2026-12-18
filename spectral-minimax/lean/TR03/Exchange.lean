module
public import TR03.Rank
@[expose] public section
noncomputable section
namespace TR03
open Finset

abbrev Weight := Finset ℕ → ℝ
def up (s : Finset ℕ) (p : Weight) (T : Finset ℕ) :=
  ∑ i ∈ s \ T, p (insert i T)

theorem countUp (s : Finset ℕ) (r : ℕ) (p : Weight) (q : Weight) :
    ∑ T ∈ powersetCard r s, q T * up s p T =
    ∑ I ∈ powersetCard (r+1) s, p I * ∑ i ∈ I, q (I.erase i) := by
  simp only [up,mul_sum, sum_sigma']
  refine sum_bij' (fun x _ => ⟨insert x.2 x.1,x.2⟩) (fun x _ => ⟨x.1.erase x.2,x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T,i⟩ h
    simp only [mem_sigma,mem_powersetCard,mem_sdiff] at h
    simp only [mem_sigma,mem_powersetCard]
    exact ⟨⟨insert_subset h.2.1 h.1.1,by rw [card_insert_of_notMem h.2.2,h.1.2]⟩,mem_insert_self _ _⟩
  · rintro ⟨I,i⟩ h
    simp only [mem_sigma,mem_powersetCard] at h
    simp only [mem_sigma,mem_powersetCard]
    exact ⟨ ⟨(erase_subset _ _).trans h.1.1,
      by rw [card_erase_of_mem h.2,h.1.2]; omega⟩, mem_sdiff.mpr ⟨h.1.1 h.2,notMem_erase _ _⟩⟩
  · rintro ⟨T,i⟩ h
    simp only [mem_sigma,mem_sdiff] at h
    simp [erase_insert h.2.2]
  · rintro ⟨I,i⟩ h
    simp only [mem_sigma] at h
    simp [insert_erase h.2]
  · rintro ⟨T,i⟩ h
    simp only [mem_sigma,mem_sdiff] at h
    simp [erase_insert h.2.2,mul_comm]

theorem totalUp (s : Finset ℕ) (r : ℕ) (p : Weight) :
    ∑ T ∈ powersetCard r s, up s p T =
    ((r:ℝ)+1) * ∑ I ∈ powersetCard (r+1) s, p I := by
  have h := countUp s r p (fun _ => 1)
  simp only [one_mul] at h
  rw [h,mul_sum]
  apply sum_congr rfl
  intro I hi
  simp [(mem_powersetCard.mp hi).2,mul_comm]

def links (s : Finset ℕ) (r : ℕ) (p : Weight) :=
  ∀ T ∈ powersetCard r s, ∃ c : ℝ, ∃ x y : ℕ → ℝ,
    ∀ i ∈ s \ T, ∀ j ∈ s \ T, i ≠ j →
      p (insert j (insert i T)) = c*(x i*y j-y i*x j)^2

theorem localRows {s : Finset ℕ} {r : ℕ} {p : Weight} (h : links s r p)
    {T : Finset ℕ} (ht : T ∈ powersetCard r s) :
    3 * up s (fun H => (up s p H)^2) T ≤
    2 * ((s.card:ℝ)-r) * up s (up s (fun I => (p I)^2)) T := by
  obtain ⟨c,x,y,f⟩ := h T ht
  let A : ↥(s \ T) → ↥(s \ T) → ℝ :=
    fun i j => if i.val = j.val then 0 else p (insert j.val (insert i.val T))
  have a := linkBound A (by
    refine ⟨c,fun i => x i,fun i => y i,?_⟩
    intro i j
    unfold A
    split
    · rename_i he
      dsimp
      rw [he]
      ring
    · exact f _ i.property _ j.property (by assumption))
  have e (i : ↥(s \ T)) (g : ℝ → ℝ) (gz : g 0 = 0) :
      ∑ j, g (A i j) = up s (fun I => g (p I)) (insert i.val T) := by
    let z := fun j => g (if i.val = j then 0 else p (insert j (insert i.val T)))
    change ∑ j : ↥(s \ T), z ↑j = _
    rw [sum_coe_sort (s \ T) z]
    have he : s \ insert i.val T = (s \ T).erase i.val := by
      ext j
      simp [and_left_comm]
    rw [up,he,← add_sum_erase _ z i.property]
    simp only [z,ite_true,gz,zero_add]
    apply sum_congr rfl
    intro j hj
    rw [ite_eq_right (mem_erase.mp hj).1.symm]
  have e1 (i : ↥(s \ T)) : ∑ j, A i j = up s p (insert i.val T) :=
    e i id rfl
  have e2 (i : ↥(s \ T)) : ∑ j, (A i j)^2 = up s (fun I => (p I)^2) (insert i.val T) :=
    e i (fun z => z^2) (by norm_num)
  simp only [e1,e2,Fintype.card_coe,card_sdiff_of_subset (mem_powersetCard.mp ht).1,
    (mem_powersetCard.mp ht).2,Nat.cast_sub ((mem_powersetCard.mp ht).2 ▸
      card_le_card (mem_powersetCard.mp ht).1 : r ≤ s.card)] at a
  rw [sum_coe_sort (s \ T) (fun i => (up s p (insert i T))^2),
    sum_coe_sort (s \ T) (fun i => up s (fun I => (p I)^2) (insert i T))] at a
  exact a

/-- A simultaneous exchange inequality for every nonnegative system of
maximal-minor weights with two-dimensional links. -/
theorem exchange {s : Finset ℕ} {r : ℕ} {p : Weight} (h : links s r p)
    (hp : ∀ I ∈ powersetCard (r+2) s, 0 ≤ p I)
    (nz : ∃ I ∈ powersetCard (r+2) s, 0 < p I) :
    ∃ I ∈ powersetCard (r+2) s, 0 < p I ∧
      3 * (∑ i ∈ I, up s p (I.erase i)) ≤
        2 * ((s.card:ℝ)-r) * (r+2) * p I := by
  have agg := sum_le_sum (s := powersetCard r s) (fun _ ht => localRows h ht)
  rw [← mul_sum,← mul_sum,totalUp,totalUp,totalUp] at agg
  have bound : 3 * (∑ T ∈ powersetCard (r+1) s, up s p T * up s p T) ≤
      2 * ((s.card:ℝ)-r) * (r+2) * ∑ I ∈ powersetCard (r+2) s, (p I)^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < r+1)
    simp only [Nat.cast_add,Nat.cast_one,pow_two] at agg
    simp only [pow_two]
    linarith only [agg]
  rw [countUp,mul_sum,mul_sum] at bound
  by_contra! bad
  have strict (I : Finset ℕ) (hi : I ∈ powersetCard (r+2) s) (pos : 0 < p I) :
      2 * ((s.card:ℝ)-r) * (r+2) * (p I)^2 <
        3 * (p I * ∑ i ∈ I, up s p (I.erase i)) := by
    linarith only [mul_lt_mul_of_pos_left (bad I hi pos) pos]
  apply (not_lt_of_ge bound)
  apply sum_lt_sum
  · intro I hi
    rcases (hp I hi).eq_or_lt with e|l
    · simp [← e]
    exact (strict I hi l).le
  obtain ⟨I,hi,pos⟩ := nz
  exact ⟨I,hi,strict I hi pos⟩

end TR03
