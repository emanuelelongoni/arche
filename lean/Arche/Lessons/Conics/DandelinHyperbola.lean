import Arche.Lessons.Conics.Dandelin

/-!
# A steep section of a cone is a hyperbola

Certificate for `geo.conics.dandelin-hyperbola.proof`. The spheres lie in different halves
of the cone, and a point of the section lies outside the segment between the two circles.
-/

namespace Arche.Lessons.Conics.DandelinHyperbola

open Real Metric Arche.Lessons.Conics.Dandelin
open scoped RealInnerProductSpace

variable {n m : Space} {α δ s₁ s₂ : ℝ}

/-- Step 1. `s₂ < 0 < s₁`, and the hypothesis of `geo.conics.dandelin` holds for both. -/
theorem step_one (hδ : 0 < δ) (hα : 0 < sin α) (hκ0 : 0 ≤ ⟪m, n⟫) (hκ : ⟪m, n⟫ < sin α)
    (h₁ : s₁ = δ / (sin α + ⟪m, n⟫)) (h₂ : s₂ = -(δ / (sin α - ⟪m, n⟫))) :
    0 < s₁ ∧ s₂ < 0 ∧ |s₁ * ⟪m, n⟫ - δ| = |s₁| * sin α ∧
      |s₂ * ⟪m, n⟫ - δ| = |s₂| * sin α := by
  have hd1 : 0 < sin α - ⟪m, n⟫ := by linarith
  have hd2 : 0 < sin α + ⟪m, n⟫ := by linarith
  have e1 : s₁ * ⟪m, n⟫ - δ = -(s₁ * sin α) := by
    have : s₁ * (sin α + ⟪m, n⟫) = δ := by rw [h₁]; field_simp
    linarith
  have e2 : s₂ * ⟪m, n⟫ - δ = s₂ * sin α := by
    have : s₂ * (sin α - ⟪m, n⟫) = -δ := by rw [h₂]; field_simp
    linarith
  refine ⟨by rw [h₁]; positivity, by rw [h₂]; exact neg_neg_of_pos (by positivity), ?_, ?_⟩
  · rw [e1, abs_neg, abs_mul, abs_of_pos hα]
  · rw [e2, abs_mul, abs_of_pos hα]

/-- Step 1, the halves: the solid ball with the centre `sn` and the radius `|s| sin α` lies
in the solid half cone on the side of `sn`. -/
theorem half_cone (hn : ‖n‖ = 1) (hα : 0 < sin α) {s : ℝ} {X : Space}
    (hX : X ∈ closedBall (s • n) (|s| * sin α)) :
    |s| * (cos α * ‖X‖) ≤ s * ⟪X, n⟫ := by
  rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
    norm_sub_axis_sq hn, mul_pow, sq_abs, sin_sq] at hX
  nlinarith [sq_nonneg (‖X‖ - |s| * cos α), sq_abs s]

/-- Step 2. The points of the section lie outside the two circles. -/
theorem step_two (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hδ : 0 < δ) (hα : 0 < sin α)
    (hc : 0 < cos α) (hκ0 : 0 ≤ ⟪m, n⟫) (hκ : ⟪m, n⟫ < sin α)
    (h₁ : s₁ = δ / (sin α + ⟪m, n⟫)) (h₂ : s₂ = -(δ / (sin α - ⟪m, n⟫)))
    {X : Space} (hE : X ∈ plane m δ) (hC : X ∈ cone n α) :
    s₁ * cos α ^ 2 ≤ ⟪X, n⟫ ∨ ⟪X, n⟫ ≤ s₂ * cos α ^ 2 := by
  have hb := (abs_le.1 (section_bound hn hm hα hc hE hC)).2
  have hl2 := sq_lambda hn hm
  have hl0 : 0 ≤ √(1 - ⟪m, n⟫ ^ 2) := sqrt_nonneg _
  have htc : tan α * cos α = sin α := tan_mul_cos hc.ne'
  have hsc := sin_sq_add_cos_sq α
  generalize √(1 - ⟪m, n⟫ ^ 2) = l at hb hl2 hl0
  generalize ⟪m, n⟫ = κ at *
  generalize ⟪X, n⟫ = h at *
  have hcs : κ * sin α + l * cos α ≤ 1 := unit_bound (by linarith) α
  have hh : h ≠ 0 := by
    rintro rfl
    rw [abs_zero] at hb
    linarith
  rcases lt_or_gt_of_ne hh with hh | hh
  · right
    rw [abs_of_neg hh] at hb
    have need : cos α ^ 2 * (l * tan α - κ) ≤ sin α - κ := by
      have e : cos α ^ 2 * (l * tan α - κ) = sin α * (l * cos α + κ * sin α) - κ := by
        have : cos α ^ 2 * (l * tan α) = sin α * (l * cos α) := by rw [← htc]; ring
        rw [mul_sub, this, show cos α ^ 2 = 1 - sin α ^ 2 by linarith]; ring
      have : sin α * (l * cos α + κ * sin α) ≤ sin α * 1 := by gcongr; linarith
      rw [e]; linarith
    have key : δ * cos α ^ 2 ≤ -h * (sin α - κ) :=
      calc δ * cos α ^ 2 ≤ -h * (l * tan α - κ) * cos α ^ 2 := by gcongr; linarith
        _ = -h * (cos α ^ 2 * (l * tan α - κ)) := by ring
        _ ≤ -h * (sin α - κ) := mul_le_mul_of_nonneg_left need (by linarith)
    have : δ * cos α ^ 2 / (sin α - κ) ≤ -h := by rwa [div_le_iff₀ (by linarith)]
    rw [h₂, show -(δ / (sin α - κ)) * cos α ^ 2 = -(δ * cos α ^ 2 / (sin α - κ)) by ring]
    linarith
  · left
    rw [abs_of_pos hh] at hb
    have need : cos α ^ 2 * (κ + l * tan α) ≤ sin α + κ := by
      have e : cos α ^ 2 * (κ + l * tan α) = cos α ^ 2 * κ + sin α * (l * cos α) := by
        rw [← htc]; ring
      have a1 : cos α ^ 2 * κ ≤ 1 * κ := by gcongr; nlinarith
      have a2 : sin α * (l * cos α) ≤ sin α * 1 := by
        gcongr
        nlinarith [mul_nonneg hκ0 hα.le]
      rw [e]; linarith
    have key : δ * cos α ^ 2 ≤ h * (sin α + κ) :=
      calc δ * cos α ^ 2 ≤ h * (κ + l * tan α) * cos α ^ 2 := by gcongr; linarith
        _ = h * (cos α ^ 2 * (κ + l * tan α)) := by ring
        _ ≤ h * (sin α + κ) := mul_le_mul_of_nonneg_left need hh.le
    rw [h₁, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    exact key

/-- `geo.conics.dandelin-hyperbola.proof`: the parts (a), (b) and (c). -/
theorem dandelin_hyperbola (n m : Space) (α δ s₁ s₂ : ℝ) (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (h0 : 0 < α) (h1 : α < π / 2) (hδ : 0 < δ) (hκ0 : 0 ≤ ⟪m, n⟫) (hκ : ⟪m, n⟫ < sin α)
    (h₁ : s₁ = δ / (sin α + ⟪m, n⟫)) (h₂ : s₂ = -(δ / (sin α - ⟪m, n⟫))) :
    0 < s₁ ∧ s₂ < 0 ∧ ∃ F₁ F₂ : Space,
      (sphere (s₁ • n) (|s₁| * sin α) ∩ plane m δ = {F₁} ∧
        IsCircle (sphere (s₁ • n) (|s₁| * sin α) ∩ cone n α)) ∧
      (sphere (s₂ • n) (|s₂| * sin α) ∩ plane m δ = {F₂} ∧
        IsCircle (sphere (s₂ • n) (|s₂| * sin α) ∩ cone n α)) ∧
      (closedBall (s₁ • n) (|s₁| * sin α) ⊆ {X | cos α * ‖X‖ ≤ ⟪X, n⟫} ∧
        closedBall (s₂ • n) (|s₂| * sin α) ⊆ {X | ⟪X, n⟫ ≤ -(cos α * ‖X‖)}) ∧
      (∀ X ∈ plane m δ,
        (X ∈ cone n α ↔ |dist X F₁ - dist X F₂| = (s₁ - s₂) * cos α)) ∧
      dist F₁ F₂ = (s₁ - s₂) * √(1 - ⟪m, n⟫ ^ 2) ∧
      (s₁ - s₂) * cos α < dist F₁ F₂ := by
  have hα : 0 < sin α := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  obtain ⟨p1, p2, t1, t2⟩ := step_one hδ hα hκ0 hκ h₁ h₂
  obtain ⟨a1, -, b1, c1⟩ := dandelin n m α δ s₁ hn hm h0 h1 hδ p1.ne' t1
  obtain ⟨a2, -, b2, c2⟩ := dandelin n m α δ s₂ hn hm h0 h1 hδ p2.ne t2
  have q : 0 < (s₁ - s₂) * cos α := mul_pos (by linarith) hc
  -- step 5
  have hd : dist (foot n m δ s₁) (foot n m δ s₂) = (s₁ - s₂) * √(1 - ⟪m, n⟫ ^ 2) := by
    rw [dist_eq_norm, dist_foot hn hm, abs_of_pos (by linarith)]
  refine ⟨p1, p2, foot n m δ s₁, foot n m δ s₂, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨fun X hX => ?_,
    fun X hX => ?_⟩, fun X hE => ⟨fun hC => ?_, fun hdiff => ?_⟩, hd, ?_⟩
  · have := half_cone hn hα hX
    rw [abs_of_pos p1] at this
    exact le_of_mul_le_mul_left this p1
  · have := half_cone hn hα hX
    rw [abs_of_neg p2] at this
    have : -s₂ * (cos α * ‖X‖) ≤ -s₂ * -⟪X, n⟫ := by linarith
    have := le_of_mul_le_mul_left this (by linarith)
    change ⟪X, n⟫ ≤ _
    linarith
  · -- step 3
    rw [dist_eq_norm, dist_eq_norm, (c1 X hE).2.1 hC, (c2 X hE).2.1 hC]
    rcases step_two hn hm hδ hα hc hκ0 hκ h₁ h₂ hE hC with hh | hh
    · have u1 : 0 ≤ ⟪X, n⟫ / cos α - s₁ * cos α := by
        rw [sub_nonneg, le_div_iff₀ hc]; linarith
      rw [abs_of_nonneg u1, abs_of_nonneg (by linarith : 0 ≤ ⟪X, n⟫ / cos α - s₂ * cos α),
        show ⟪X, n⟫ / cos α - s₁ * cos α - (⟪X, n⟫ / cos α - s₂ * cos α) =
          -((s₁ - s₂) * cos α) by ring, abs_neg, abs_of_pos q]
    · have u2 : ⟪X, n⟫ / cos α - s₂ * cos α ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ hc]; linarith
      rw [abs_of_nonpos u2, abs_of_nonpos (by linarith : ⟪X, n⟫ / cos α - s₁ * cos α ≤ 0),
        show -(⟪X, n⟫ / cos α - s₁ * cos α) - -(⟪X, n⟫ / cos α - s₂ * cos α) =
          (s₁ - s₂) * cos α by ring, abs_of_pos q]
  · -- step 4
    rw [dist_eq_norm, dist_eq_norm] at hdiff
    obtain ⟨ε, hε, he⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧
        ‖X - foot n m δ s₂‖ - ‖X - foot n m δ s₁‖ = ε * ((s₁ - s₂) * cos α) := by
      rcases (abs_eq q.le).1 hdiff with h | h
      · exact ⟨-1, by norm_num, by linarith⟩
      · exact ⟨1, by norm_num, by linarith⟩
    have hsum : ‖X - foot n m δ s₂‖ + ‖X - foot n m δ s₁‖ =
        ε * ((⟪X, n⟫ / cos α - s₂ * cos α) + (⟪X, n⟫ / cos α - s₁ * cos α)) := by
      apply mul_left_cancel₀ q.ne'
      linear_combination ε * ((c2 X hE).1 - (c1 X hE).1)
        - ε * (‖X - foot n m δ s₂‖ + ‖X - foot n m δ s₁‖) * he
        - (s₁ - s₂) * cos α * (‖X - foot n m δ s₂‖ + ‖X - foot n m δ s₁‖) * hε
    have hu : ‖X - foot n m δ s₁‖ = ε * (⟪X, n⟫ / cos α - s₁ * cos α) := by
      linear_combination hsum / 2 - he / 2
    refine (c1 X hE).2.2 ?_
    have hεa : |ε| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hε, one_pow]
    rw [← abs_of_nonneg (norm_nonneg (X - foot n m δ s₁)), hu, abs_mul, hεa, one_mul]
  · -- step 5, the inequality
    rw [hd]
    refine mul_lt_mul_of_pos_left ?_ (by linarith)
    apply lt_of_pow_lt_pow_left₀ 2 (sqrt_nonneg _)
    rw [sq_lambda hn hm]
    nlinarith [sin_sq_add_cos_sq α]

end Arche.Lessons.Conics.DandelinHyperbola
