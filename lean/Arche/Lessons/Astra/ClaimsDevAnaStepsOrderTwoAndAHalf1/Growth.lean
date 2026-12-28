import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf1.Growth

noncomputable def f (y : ℝ) := 2 * Real.sqrt |y|

theorem certificate :
    ((fun _ : ℝ => (0:ℝ)) 0 = 0 ∧ (0 : ℝ)^2 = 0) ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivAt (fun _ => (0:ℝ)) (f 0) t ∧
      HasDerivAt (fun s => s^2) (f (t^2)) t) ∧
    (∀ (h : ℝ) (z : ℕ → ℝ), z 0 = 0 → (∀ k, z (k+1) = z k + h*f (z k)) → ∀ k, z k = 0) ∧
    ¬ ∃ L : ℝ, ∀ x ∈ Set.Ioc (0:ℝ) 1, |f x - f 0| ≤ L*|x| := by
  have zero : f 0 = 0 := by simp [f]
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · intro t ht
    rw [zero]
    refine ⟨hasDerivAt_const _ _, ?_⟩
    simpa [Pi.pow_def, f, abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht] using (hasDerivAt_id' t).pow 2
  · intro h z hz step k
    induction k with
    | zero => exact hz
    | succ k ih => simp [step, ih, zero]
  · rintro ⟨L, hl⟩
    let a := 1/(|L|+1)
    have ha : 0 < a := by unfold a; positivity
    have hu : a ≤ 1 := by unfold a; exact div_le_self (by norm_num) (by simp)
    have hb := hl (a^2) ⟨by positivity, pow_le_one₀ ha.le hu⟩
    rw [zero, sub_zero, abs_of_nonneg (sq_nonneg a), f, abs_of_nonneg (sq_nonneg a),
      Real.sqrt_sq ha.le, abs_of_pos (by positivity : 0 < 2*a)] at hb
    have : 2 ≤ L*a := le_of_mul_le_mul_right (by nlinarith) ha
    unfold a at this
    field_simp at this
    linarith [le_abs_self L, abs_nonneg L]

end Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf1.Growth
