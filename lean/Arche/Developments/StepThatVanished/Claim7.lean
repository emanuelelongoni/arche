import Arche.Lessons.First.W5Linearise.Lengths
import Arche.Lessons.First.W5Linearise.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m7` of `dev.ana.linearise.derivative.step-that-vanished`, parts 1 and 2 of
the problem "The slope of a length".
-/

namespace Arche.Developments.StepThatVanished.Claim7

open Arche.Lessons.First.W5Linearise Arche.Lessons.First.W5Linearise.Basic
open scoped RealInnerProductSpace

/-- The claim `m7`. -/
theorem certificate :
    -- 1. the quotients along a line, and no derivative at 0
    (∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V],
      (∀ (v : V) (t : ℝ), (0 < t → ‖t • v‖ / t = ‖v‖) ∧ (t < 0 → ‖t • v‖ / t = -‖v‖)) ∧
      (Nontrivial V → ¬ ∃ A : V →L[ℝ] ℝ, IsDeriv ℝ (fun x : V => ‖x‖) 0 A)) ∧
    -- 2. the derivative of the usual length at `a ≠ 0`, and the steps that it takes to 0
    (∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a : V), a ≠ 0 →
      (∀ x : V, ‖x‖ = √⟪x, x⟫) ∧
      (∃ Q : V →L[ℝ] ℝ, IsDeriv ℝ (fun x : V => ⟪x, x⟫) a Q ∧ ∀ h, Q h = 2 * ⟪a, h⟫) ∧
      ∃ D : V →L[ℝ] ℝ, IsDeriv ℝ (fun x : V => ‖x‖) a D ∧ (∀ h, D h = ⟪a, h⟫ / ‖a‖) ∧
        ∀ h, D h = 0 ↔ ⟪a, h⟫ = 0) := by
  refine ⟨fun V _ _ => ⟨fun v t => ⟨fun ht => ?_, fun ht => ?_⟩, ?_⟩, fun V _ _ a ha => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_div_cancel_left₀ _ ht.ne']
  · rw [norm_smul, Real.norm_eq_abs, abs_of_neg ht, neg_mul, neg_div,
      mul_div_cancel_left₀ _ ht.ne]
  · rintro _ ⟨A, hA⟩
    exact Lengths.part_a (isDeriv_iff_hasFDerivAt.mp hA).differentiableAt
  · have root : ∀ x : V, ‖x‖ = √⟪x, x⟫ := norm_eq_sqrt_real_inner
    obtain ⟨D, hD, h⟩ := Lengths.part_b ha
    rw [← root a] at h
    refine ⟨root, ⟨_, isDeriv_iff_hasFDerivAt.mpr (Lengths.square a), fun h => rfl⟩, D,
      isDeriv_iff_hasFDerivAt.mpr ?_, h, fun k => ?_⟩
    · rw [funext root]
      exact hD
    · rw [h, div_eq_zero_iff, or_iff_left (norm_ne_zero_iff.mpr ha)]

end Arche.Developments.StepThatVanished.Claim7
