import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf1.Best

theorem certificate (C ρ : ℝ) (hc : 0 < C) (hr : 0 < ρ) :
    let a := Real.sqrt (ρ/C)
    0 < a ∧ C*a = ρ/a ∧ ∀ h : ℝ, 0 < h →
      C*a + ρ/a ≤ C*h + ρ/h ∧ (C*a + ρ/a = C*h + ρ/h ↔ h = a) := by
  intro a
  have ha : 0 < a := by unfold a; positivity
  have sq : a^2 = ρ/C := Real.sq_sqrt (by positivity)
  have he := (eq_div_iff hc.ne').mp sq
  have bal : C*a = ρ/a := (eq_div_iff ha.ne').mpr (by linarith)
  refine ⟨ha, bal, fun h hh => ?_⟩
  have diff : C*h + ρ/h - (C*a + ρ/a) = C*(h-a)^2/h := by
    rw [← bal]
    field_simp
    linarith
  constructor
  · exact sub_nonneg.mp (diff.symm ▸ (by positivity : 0 ≤ C*(h-a)^2/h))
  · constructor
    · intro e
      rw [e, sub_self] at diff
      by_contra hn
      have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
      exact (by positivity : 0 < C*(h-a)^2/h).ne diff
    · rintro rfl
      rfl

end Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf1.Best
