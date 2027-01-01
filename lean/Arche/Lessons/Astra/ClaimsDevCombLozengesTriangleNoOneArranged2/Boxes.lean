import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Labels

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Boxes

open Labels Concentration Filter Finset Arche.Lessons.Tilings.Lozenges
open scoped Topology

noncomputable section

private def columns (P : Point) (n : ℕ) : Finset ℕ :=
  Ico ⌊(n : ℝ) * P.1⌋₊ (⌊(n : ℝ) * P.1⌋₊ + n.sqrt)

private def rows (P : Point) (n : ℕ) : Finset ℤ :=
  Ico ⌊(n : ℝ) * P.2⌋ (⌊(n : ℝ) * P.2⌋ + n.sqrt)

/-- A square with a diverging number of mesh steps and shrinking diameter. -/
def square (P : Point) : Windows := fun n => columns P n ×ˢ rows P n

private theorem columns_card (P : Point) (n : ℕ) : (columns P n).card = n.sqrt := by
  simp [columns]

private theorem rows_card (P : Point) (n : ℕ) : (rows P n).card = n.sqrt := by
  simp [rows]

theorem square_card (P : Point) (n : ℕ) : (square P n).card = n.sqrt * n.sqrt := by
  rw [square, card_product, columns_card, rows_card]

private theorem reciprocal :
    Tendsto (fun n : ℕ => 1 / (n.sqrt : ℝ)) atTop (𝓝 0) := by
  have hs : Tendsto Nat.sqrt atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    exact (eventually_ge_atTop (k ^ 2)).mono fun _ h => Nat.le_sqrt'.mpr h
  exact tendsto_one_div_atTop_nhds_zero_nat.comp hs

theorem square_deep (P : Point) : deep (square P) := by
  apply reciprocal.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hr : (rows P n).Nonempty := card_pos.mp (by rw [rows_card]; exact Nat.sqrt_pos.mpr hn)
  have hk : 0 < (n.sqrt : ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr hn
  rw [square_card, lines, square, product_image_fst hr, columns_card, Nat.cast_mul]
  field_simp

private theorem coord_error {n : ℕ} (hn : 0 < n) {x y : ℝ}
    (hl : (n : ℝ) * x - 1 < y) (hu : y < (n : ℝ) * x + n.sqrt) :
    dist (y / n) x < 1 / (n.sqrt : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk : 0 < (n.sqrt : ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr hn
  have hk' : (1 : ℝ) ≤ n.sqrt := by exact_mod_cast Nat.sqrt_pos.mpr hn
  have hs : (n.sqrt : ℝ) ^ 2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  rw [Real.dist_eq, div_sub' hn'.ne', abs_div, abs_of_pos hn']
  apply lt_of_lt_of_le (b := (n.sqrt : ℝ) / n)
  · apply (div_lt_div_iff_of_pos_right hn').mpr
    rw [abs_lt]
    constructor <;> linarith
  · rw [div_le_div_iff₀ hn' hk, one_mul, ← pow_two]
    exact hs

theorem square_focuses (P : Point) (ht : 0 < P.1) : focuses (square P) P := by
  intro δ hd
  filter_upwards [eventually_gt_atTop (0 : ℕ), reciprocal.eventually_lt_const hd]
    with n hn hk
  intro p hp
  simp only [square, columns, rows, mem_product, mem_Ico] at hp
  obtain ⟨⟨htl, htu⟩, hxl, hxu⟩ := hp
  rw [position, Prod.dist_eq]
  refine (max_lt (coord_error hn ?_ ?_) (coord_error hn ?_ ?_)).trans hk
  · exact (sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)).trans_le (Nat.cast_le.mpr htl)
  · have hf := Nat.floor_le (show 0 ≤ (n : ℝ) * P.1 by positivity)
    have h : (p.1 : ℝ) < ⌊(n : ℝ) * P.1⌋₊ + (n.sqrt : ℝ) := by exact_mod_cast htu
    exact h.trans_le (add_le_add_left hf _)
  · exact (sub_lt_iff_lt_add.mpr (Int.lt_floor_add_one _)).trans_le (Int.cast_le.mpr hxl)
  · have h : (p.2 : ℝ) < ⌊(n : ℝ) * P.2⌋ + (n.sqrt : ℝ) := by exact_mod_cast hxu
    exact h.trans_le (add_le_add_left (Int.floor_le _) _)

private def region : Set Point :=
  {P | 0 < P.1 ∧ P.1 < 2 ∧ 0 < P.2 ∧ P.2 < 2 ∧ P.1 - 1 < P.2 ∧ P.2 < 1 + P.1}

private theorem region_open : IsOpen region := by
  simp only [region, Set.ofPred_and]
  repeat' first | apply IsOpen.inter | apply isOpen_lt <;> fun_prop

private theorem valid_of_region {p : Tag} {n : ℕ} (hn : 0 < n) (hp : position n p ∈ region) :
    valid n p := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [region, Set.mem_ofPred, position] at hp
  field_simp at hp
  simp only [zero_mul, mul_comm (n : ℝ) 2] at hp
  have ht : (p.1 : ℤ) < 2 * n := by exact_mod_cast hp.2.1
  have hx : 0 < p.2 ∧ p.2 < 2 * n := by exact_mod_cast And.intro hp.2.2.1 hp.2.2.2.1
  have h : (p.1 : ℤ) - n < p.2 ∧ p.2 < n + (p.1 : ℤ) := by
    exact_mod_cast hp.2.2.2.2
  rw [valid, face, inside_up]
  omega

/-- All six strict inequalities are preserved by sufficiently small squares. -/
theorem interior (P : Point) (ht : 0 < P.1) (ht' : P.1 < 2)
    (hx : 0 < P.2) (hx' : P.2 < 2) (hl : P.1 - 1 < P.2) (hu : P.2 < 1 + P.1) :
    ∃ W, admissible W ∧ focuses W P ∧ deep W := by
  have hP : P ∈ region := ⟨ht, ht', hx, hx', hl, hu⟩
  have hf := square_focuses P ht
  refine ⟨square P, ?_, hf, square_deep P⟩
  obtain ⟨δ, hd, hb⟩ := Metric.isOpen_iff.mp region_open _ hP
  filter_upwards [eventually_gt_atTop (0 : ℕ), hf δ hd] with n hn hs
  have hk := Nat.sqrt_pos.mpr hn
  refine ⟨card_pos.mp (by rw [square_card]; exact Nat.mul_pos hk hk), ?_⟩
  exact fun p hp => valid_of_region hn (hb (Metric.mem_ball.mpr (hs p hp)))

private def gridVertex : Fin 6 → ℕ × ℕ :=
  ![(0, 0), (0, 1), (1, 2), (2, 2), (2, 1), (1, 0)]

/-- Scale the six integer vertex pairs by `n - 1` so the up triangles fit. -/
def cornerTag (i : Fin 6) (n : ℕ) : Tag :=
  ((n - 1) * (gridVertex i).1, ((n - 1 : ℕ) : ℤ) * (gridVertex i).2)

theorem cornerTag_valid (i : Fin 6) {n : ℕ} (hn : 0 < n) :
    valid n (cornerTag i n) := by
  fin_cases i <;> norm_num [valid, face, inside_up, cornerTag, gridVertex] <;> omega

private theorem scale_limit :
    Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Nat.cast_sub hn, Nat.cast_one, sub_div, div_self hn'.ne']

theorem cornerTag_limit (i : Fin 6) :
    Tendsto (fun n => position n (cornerTag i n)) atTop (𝓝 (vertex i)) := by
  have h := (scale_limit.mul_const ((gridVertex i).1 : ℝ)).prodMk_nhds
    (scale_limit.mul_const ((gridVertex i).2 : ℝ))
  have hv : vertex i = (((gridVertex i).1 : ℝ), ((gridVertex i).2 : ℝ)) := by
    fin_cases i <;> norm_num [vertex, gridVertex]
  rw [hv]
  simpa only [position, cornerTag, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, one_mul,
    div_mul_eq_mul_div] using h

theorem corner (i : Fin 6) :
    ∃ p : ℕ → Tag, (∀ᶠ n in atTop, valid n (p n)) ∧
      Tendsto (fun n => position n (p n)) atTop (𝓝 (vertex i)) :=
  ⟨cornerTag i, (eventually_gt_atTop 0).mono fun _ hn => cornerTag_valid i hn, cornerTag_limit i⟩

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Boxes
