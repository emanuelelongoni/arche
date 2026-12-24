import Mathlib

open Real Set Filter MeasureTheory Topology
namespace Arche.Lessons.GammaFunction.FalseUnique

noncomputable def wave (x : ℝ) := Gamma x * (1 + 1/2 * sin (2 * π * x))

/-- ana.gamma.false-unique.witness, including the corrected assertion. -/
theorem witness :
    (∀ x > 0, 0 < wave x) ∧ ContinuousOn wave (Ioi 0) ∧ wave 1 = 1 ∧
    (∀ x > 0, wave (x+1) = x * wave x) ∧
    wave (1/4) = 3/2 * Gamma (1/4) ∧ wave (1/4) ≠ Gamma (1/4) ∧
    (∀ f : ℝ → ℝ, (∀ x > 0, 0 < f x) → ContinuousOn f (Ioi 0) → f 1 = 1 →
      (∀ x > 0, f (x+1) = x * f x) → ConvexOn ℝ (Ioi 0) (log ∘ f) →
      EqOn f Gamma (Ioi 0)) := by
  have pos : ∀ x > 0, 0 < wave x := by
    intro x hx
    exact mul_pos (Gamma_pos_of_pos hx) (by linarith [neg_one_le_sin (2 * π * x)])
  have cont : ContinuousOn wave (Ioi 0) := by
    intro x hx
    change 0 < x at hx
    have hg : ContinuousAt Gamma x := (Real.differentiableAt_Gamma (by
      intro m
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      linarith)).continuousAt
    exact (hg.mul (by fun_prop : ContinuousAt (fun t => 1 + 1/2 * sin (2 * π * t)) x)).continuousWithinAt
  have one : wave 1 = 1 := by simp [wave, sin_two_pi]
  have recu : ∀ x > 0, wave (x+1) = x * wave x := by
    intro x hx
    unfold wave
    rw [Gamma_add_one hx.ne', mul_add (2 * π), mul_one, sin_add_two_pi]
    ring
  have quarter : wave (1/4) = 3/2 * Gamma (1/4) := by
    unfold wave
    rw [show 2 * π * (1/4) = π/2 by ring, sin_pi_div_two]
    ring
  refine ⟨pos, cont, one, recu, quarter, ?_, ?_⟩
  · linarith [Gamma_pos_of_pos (show (0:ℝ) < 1/4 by norm_num)]
  · intro f hp _ ho hr hc
    exact eq_Gamma_of_log_convex hc (fun {x} => hr x) (fun {x} => hp x) ho

end Arche.Lessons.GammaFunction.FalseUnique
