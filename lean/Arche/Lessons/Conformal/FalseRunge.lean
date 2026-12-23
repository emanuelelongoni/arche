import Mathlib

open Complex Metric Set
namespace Arche.Lessons.Conformal.FalseRunge

/-- ana.conformal.false-runge.witness. The reciprocal on the unit circle
has uniform error at least one against every complex polynomial. -/
theorem obstruction :
    IsCompact (sphere (0 : ℂ) 1) ∧ IsOpen ({0}ᶜ : Set ℂ) ∧
    sphere (0 : ℂ) 1 ⊆ {0}ᶜ ∧
    DifferentiableOn ℂ (fun z : ℂ => z⁻¹) {0}ᶜ ∧
    ∀ p : Polynomial ℂ, ∃ z ∈ sphere (0 : ℂ) 1, 1 ≤ ‖z⁻¹ - p.eval z‖ := by
  have hs : sphere (0 : ℂ) 1 ⊆ {0}ᶜ := by
    intro z hz
    change z ≠ 0
    rintro rfl
    simp at hz
  have hd : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) {0}ᶜ :=
    differentiableOn_id.inv (fun _ hz => hz)
  refine ⟨isCompact_sphere _ _, isClosed_singleton.isOpen_compl, hs, hd, ?_⟩
  intro p
  have hi : (∮ z in C((0 : ℂ), 1), z⁻¹) = 2 * Real.pi * I := by
    simpa using circleIntegral.integral_sub_inv_of_mem_ball
      (mem_ball_self (x := (0 : ℂ)) zero_lt_one)
  obtain ⟨g, hg⟩ := p.differentiable.isExactOn_univ
  have hp : (∮ z in C((0 : ℂ), 1), p.eval z) = 0 :=
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt zero_le_one
      (fun z _ => (hg z (mem_univ _)).hasDerivWithinAt)
  have hc := hd.continuousOn.mono hs
  have hpc := p.differentiable.continuous.continuousOn (s := sphere (0 : ℂ) 1)
  obtain ⟨w, hw, hmax⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn
    ⟨1, by simp⟩ (hc.sub hpc).norm
  refine ⟨w, hw, ?_⟩
  have h := circleIntegral.norm_integral_le_of_norm_le_const
    (f := fun z => z⁻¹ - p.eval z) (c := 0) (R := 1)
    (C := ‖w⁻¹ - p.eval w‖) zero_le_one (fun _ hz => hmax hz)
  rw [circleIntegral.integral_sub (hc.circleIntegrable zero_le_one)
    (hpc.circleIntegrable zero_le_one), hi, hp, sub_zero, norm_mul, norm_I,
    mul_one, norm_mul, norm_ofNat, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    mul_one] at h
  exact le_of_mul_le_mul_left (by simpa using h :
    2 * Real.pi * 1 ≤ 2 * Real.pi * ‖w⁻¹ - p.eval w‖) (by positivity)

end Arche.Lessons.Conformal.FalseRunge
