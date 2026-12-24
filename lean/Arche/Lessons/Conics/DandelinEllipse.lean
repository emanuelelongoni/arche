import Arche.Lessons.Conics.Dandelin

/-!
# A flat section of a cone is an ellipse

Certificate for `geo.conics.dandelin-ellipse.proof`. A point of the section lies between
the two circles in which the spheres touch the cone.
-/

namespace Arche.Lessons.Conics.DandelinEllipse

open Real Metric Arche.Lessons.Conics.Dandelin
open scoped RealInnerProductSpace

variable {n m : Space} {α δ s₁ s₂ : ℝ}

/-- Step 1. `0 < s₁ < s₂`, and the hypothesis of `geo.conics.dandelin` holds for both. -/
theorem step_one (hδ : 0 < δ) (hα : 0 < sin α) (hκ : sin α < ⟪m, n⟫)
    (h₁ : s₁ = δ / (⟪m, n⟫ + sin α)) (h₂ : s₂ = δ / (⟪m, n⟫ - sin α)) :
    0 < s₁ ∧ s₁ < s₂ ∧ |s₁ * ⟪m, n⟫ - δ| = |s₁| * sin α ∧
      |s₂ * ⟪m, n⟫ - δ| = |s₂| * sin α := by
  have hd1 : 0 < ⟪m, n⟫ - sin α := by linarith
  have hd2 : 0 < ⟪m, n⟫ + sin α := by linarith
  have p1 : 0 < s₁ := by rw [h₁]; positivity
  have p2 : 0 < s₂ := by rw [h₂]; positivity
  have e1 : s₁ * ⟪m, n⟫ - δ = -(s₁ * sin α) := by
    have : s₁ * (⟪m, n⟫ + sin α) = δ := by rw [h₁]; field_simp
    linarith
  have e2 : s₂ * ⟪m, n⟫ - δ = s₂ * sin α := by
    have : s₂ * (⟪m, n⟫ - sin α) = δ := by rw [h₂]; field_simp
    linarith
  refine ⟨p1, ?_, ?_, ?_⟩
  · rw [h₁, h₂]
    exact div_lt_div_of_pos_left hδ hd1 (by linarith)
  · rw [e1, abs_neg, abs_mul, abs_of_pos hα]
  · rw [e2, abs_mul, abs_of_pos hα]

/-- Step 2. The points of the section lie between the two circles. -/
theorem step_two (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hδ : 0 < δ) (hα : 0 < sin α)
    (hc : 0 < cos α) (hκ : sin α < ⟪m, n⟫)
    (h₁ : s₁ = δ / (⟪m, n⟫ + sin α)) (h₂ : s₂ = δ / (⟪m, n⟫ - sin α))
    {X : Space} (hE : X ∈ plane m δ) (hC : X ∈ cone n α) :
    s₁ * cos α ≤ ⟪X, n⟫ / cos α ∧ ⟪X, n⟫ / cos α ≤ s₂ * cos α := by
  have hb := section_bound hn hm hα hc hE hC
  have hl2 := sq_lambda hn hm
  have hl0 : 0 ≤ √(1 - ⟪m, n⟫ ^ 2) := sqrt_nonneg _
  have htc : tan α * cos α = sin α := tan_mul_cos hc.ne'
  have ht : 0 < tan α := by rw [tan_eq_sin_div_cos]; positivity
  have hsc := sin_sq_add_cos_sq α
  generalize √(1 - ⟪m, n⟫ ^ 2) = l at hb hl2 hl0
  generalize ⟪m, n⟫ = κ at *
  generalize ⟪X, n⟫ = h at *
  have hlc : l < cos α := by
    apply lt_of_pow_lt_pow_left₀ 2 hc.le
    nlinarith
  -- `κ > λ tan α`
  have hκt : l * tan α < κ := by
    have : l * tan α * cos α < κ * cos α := by
      rw [mul_assoc, htc]
      calc l * sin α < cos α * sin α := by gcongr
        _ = sin α * cos α := mul_comm _ _
        _ < κ * cos α := by gcongr
    exact lt_of_mul_lt_mul_right this hc.le
  have hlt : 0 ≤ l * tan α := by positivity
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  -- `h > 0`
  have hh : 0 < h := by
    by_contra hneg
    have hneg : h ≤ 0 := not_lt.1 hneg
    rw [abs_of_nonpos hneg] at hb2
    have : h * (κ - l * tan α) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg (by linarith)
    linarith
  rw [abs_of_pos hh] at hb1 hb2
  have lower : δ / (κ + l * tan α) ≤ h := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have upper : h ≤ δ / (κ - l * tan α) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  -- the two inequalities that are needed
  have hcs : κ * sin α + l * cos α ≤ 1 := unit_bound (by linarith) α
  have need1 : cos α ^ 2 * (κ + l * tan α) ≤ κ + sin α := by
    have e : cos α ^ 2 * (κ + l * tan α) = cos α ^ 2 * κ + sin α * (l * cos α) := by
      rw [← htc]; ring
    have a1 : cos α ^ 2 * κ ≤ 1 * κ :=
      mul_le_mul_of_nonneg_right (cos_sq_le_one α) (hα.trans hκ).le
    have a2 : sin α * (l * cos α) ≤ sin α * 1 := by
      gcongr
      nlinarith [mul_pos (hα.trans hκ) hα]
    rw [e]; linarith
  have need2 : κ - sin α ≤ cos α ^ 2 * (κ - l * tan α) := by
    have e : cos α ^ 2 * (κ - l * tan α) = cos α ^ 2 * κ - sin α * (l * cos α) := by
      rw [← htc]; ring
    have a1 : sin α * (κ * sin α + l * cos α) ≤ sin α * 1 := by gcongr
    have a2 : cos α ^ 2 * κ = κ - sin α ^ 2 * κ := by
      rw [show cos α ^ 2 = 1 - sin α ^ 2 by linarith]; ring
    rw [e, a2]; linarith
  constructor
  · rw [le_div_iff₀ hc]
    refine le_trans ?_ lower
    rw [h₁, show δ / (κ + sin α) * cos α * cos α = δ * cos α ^ 2 / (κ + sin α) by ring,
      div_le_div_iff₀ (by linarith) (by linarith)]
    calc δ * cos α ^ 2 * (κ + l * tan α) = δ * (cos α ^ 2 * (κ + l * tan α)) := by ring
      _ ≤ δ * (κ + sin α) := by gcongr
  · rw [div_le_iff₀ hc]
    refine upper.trans ?_
    rw [h₂, show δ / (κ - sin α) * cos α * cos α = δ * cos α ^ 2 / (κ - sin α) by ring,
      div_le_div_iff₀ (by linarith) (by linarith)]
    calc δ * (κ - sin α) ≤ δ * (cos α ^ 2 * (κ - l * tan α)) := by gcongr
      _ = δ * cos α ^ 2 * (κ - l * tan α) := by ring

/-- `geo.conics.dandelin-ellipse.proof`: the parts (a), (b) and (c). -/
theorem dandelin_ellipse (n m : Space) (α δ s₁ s₂ : ℝ) (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (h0 : 0 < α) (h1 : α < π / 2) (hδ : 0 < δ) (hκ : sin α < ⟪m, n⟫)
    (h₁ : s₁ = δ / (⟪m, n⟫ + sin α)) (h₂ : s₂ = δ / (⟪m, n⟫ - sin α)) :
    ∃ F₁ F₂ : Space,
      (sphere (s₁ • n) (s₁ * sin α) ∩ plane m δ = {F₁} ∧
        IsCircle (sphere (s₁ • n) (s₁ * sin α) ∩ cone n α)) ∧
      (sphere (s₂ • n) (s₂ * sin α) ∩ plane m δ = {F₂} ∧
        IsCircle (sphere (s₂ • n) (s₂ * sin α) ∩ cone n α)) ∧
      (∀ X ∈ plane m δ,
        (X ∈ cone n α ↔ dist X F₁ + dist X F₂ = (s₂ - s₁) * cos α)) ∧
      dist F₁ F₂ = (s₂ - s₁) * √(1 - ⟪m, n⟫ ^ 2) ∧
      dist F₁ F₂ < (s₂ - s₁) * cos α := by
  have hα : 0 < sin α := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  obtain ⟨p1, p12, t1, t2⟩ := step_one hδ hα hκ h₁ h₂
  have p2 := p1.trans p12
  obtain ⟨a1, -, b1, c1⟩ := dandelin n m α δ s₁ hn hm h0 h1 hδ p1.ne' t1
  obtain ⟨a2, -, b2, c2⟩ := dandelin n m α δ s₂ hn hm h0 h1 hδ p2.ne' t2
  rw [tangentSphere, abs_of_pos p1] at a1 b1
  rw [tangentSphere, abs_of_pos p2] at a2 b2
  -- step 5
  have hd : dist (foot n m δ s₁) (foot n m δ s₂) = (s₂ - s₁) * √(1 - ⟪m, n⟫ ^ 2) := by
    rw [dist_eq_norm, dist_foot hn hm, abs_sub_comm, abs_of_pos (by linarith)]
  refine ⟨foot n m δ s₁, foot n m δ s₂, ⟨a1, b1⟩, ⟨a2, b2⟩, fun X hE => ⟨fun hC => ?_,
    fun hsum => ?_⟩, hd, ?_⟩
  · -- step 3
    obtain ⟨lo, up⟩ := step_two hn hm hδ hα hc hκ h₁ h₂ hE hC
    rw [dist_eq_norm, dist_eq_norm, (c1 X hE).2.1 hC, (c2 X hE).2.1 hC,
      abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    ring
  · -- step 4
    rw [dist_eq_norm, dist_eq_norm] at hsum
    have q : 0 < (s₂ - s₁) * cos α := mul_pos (by linarith) hc
    have hdiff : ‖X - foot n m δ s₁‖ - ‖X - foot n m δ s₂‖ =
        (⟪X, n⟫ / cos α - s₁ * cos α) + (⟪X, n⟫ / cos α - s₂ * cos α) := by
      apply mul_left_cancel₀ q.ne'
      linear_combination (c1 X hE).1 - (c2 X hE).1
        - (‖X - foot n m δ s₁‖ - ‖X - foot n m δ s₂‖) * hsum
    have hu : ‖X - foot n m δ s₁‖ = ⟪X, n⟫ / cos α - s₁ * cos α := by
      linear_combination hsum / 2 + hdiff / 2
    exact (c1 X hE).2.2 (by rw [← hu, abs_of_nonneg (norm_nonneg _)])
  · -- step 5, the inequality
    rw [hd]
    refine mul_lt_mul_of_pos_left ?_ (by linarith)
    apply lt_of_pow_lt_pow_left₀ 2 hc.le
    rw [sq_lambda hn hm]
    nlinarith [sin_sq_add_cos_sq α]

/-- The closing remark of the statement: if the plane is orthogonal to the axis, the foci
coincide and the section is a circle. -/
theorem orthogonal_section (n : Space) (α δ : ℝ) (hn : ‖n‖ = 1)
    (h0 : 0 < α) (h1 : α < π / 2) (hδ : 0 < δ) :
    foot n n δ (δ / (1 + sin α)) = foot n n δ (δ / (1 - sin α)) ∧
      IsCircle (plane n δ ∩ cone n α) := by
  have hα : 0 < sin α := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  constructor
  · simp only [foot, hnn]; module
  · have := step_two_circle (s := δ / cos α ^ 2) hn hα hc (by positivity)
    convert this using 1
    ext X
    rw [div_mul_cancel₀ _ (by positivity : cos α ^ 2 ≠ 0)]
    exact and_comm

end Arche.Lessons.Conics.DandelinEllipse
