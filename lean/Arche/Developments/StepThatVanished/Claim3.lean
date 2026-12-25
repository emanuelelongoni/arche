import Arche.Lessons.First.W5Linearise.FalseDirections
import Arche.Lessons.First.W5Linearise.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m3` of `dev.ana.linearise.derivative.step-that-vanished`, stated in the
section "Is it enough to look along lines?".

`FalseDirections.f` is the wall over the parabola, `FalseDirections.Claim` the statement of the block
"Then the lines decide?".
-/

namespace Arche.Developments.StepThatVanished.Claim3

open Filter Topology
open Arche.Lessons.First.W5Linearise Arche.Lessons.First.W5Linearise.Basic

/-- The claim `m3`. -/
theorem certificate :
    -- the derivative gives the slope along each line, and so it is unique
    (∀ (𝕜 V W : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
      [NormedAddCommGroup W] [NormedSpace 𝕜 W] (U : Set V) (f : V → W) (a : V),
      IsOpen U → a ∈ U →
      (∀ A : V →L[𝕜] W, IsDerivOn 𝕜 U f a A → ∀ v : V,
        Tendsto (fun t : 𝕜 => t⁻¹ • (f (a + t • v) - f a)) (𝓝[≠] 0) (𝓝 (A v))) ∧
      ∀ A B : V →L[𝕜] W, IsDerivOn 𝕜 U f a A → IsDerivOn 𝕜 U f a B → A = B) ∧
    -- the wall: height 1 over the parabola without the origin, 0 elsewhere
    (∀ x y : ℝ, (y = x ^ 2 ∧ x ≠ 0 → FalseDirections.f ![x, y] = 1) ∧
      (¬ (y = x ^ 2 ∧ x ≠ 0) → FalseDirections.f ![x, y] = 0)) ∧
    -- each line through 0 meets the wall in at most one point
    (∀ v : Fin 2 → ℝ, {p | (∃ t : ℝ, p = t • v) ∧ FalseDirections.f p = 1}.Subsingleton) ∧
    -- near 0 the ground is flat along each line, so all slopes are 0
    (∀ v : Fin 2 → ℝ, (∃ δ > 0, ∀ t : ℝ, |t| < δ → FalseDirections.f (t • v) = 0) ∧
      Tendsto (fun t : ℝ => (FalseDirections.f (t • v) - FalseDirections.f 0) / t)
        (𝓝[≠] 0) (𝓝 0)) ∧
    -- but points of the wall are as close to 0 as one likes, and the function is not continuous
    (∀ ε > 0, ∃ p : Fin 2 → ℝ, ‖p‖ < ε ∧ FalseDirections.f p = 1) ∧
    ¬ ContinuousAt FalseDirections.f 0 ∧
    (∀ A : (Fin 2 → ℝ) →L[ℝ] ℝ, ¬ IsDeriv ℝ FalseDirections.f 0 A) ∧
    -- the statement of the block is false
    ¬ FalseDirections.Claim := by
  refine ⟨fun 𝕜 V W _ _ _ _ _ U f a hU ha => ⟨fun A hA => along_line hU ha hA,
      fun A B => unique hU ha⟩,
    fun x y => ⟨fun h => by simp [FalseDirections.f, h.1, h.2], fun h => ?_⟩, fun v => ?_, fun v =>
      ⟨?_, by simpa using FalseDirections.along_lines v⟩, fun ε hε => ?_,
    FalseDirections.not_continuousAt,
    fun A h => FalseDirections.not_differentiable A (isDeriv_iff_hasFDerivAt.mp h),
    FalseDirections.refuted.2.2.2.2⟩
  · simpa [FalseDirections.f] using h
  · -- a point `t v` on the wall has `t = v₁ / v₀²`
    have key : ∀ t : ℝ, FalseDirections.f (t • v) = 1 → t = v 1 / v 0 ^ 2 := by
      intro t h
      have ht : t ≠ 0 := by
        rintro rfl
        rw [zero_smul, FalseDirections.f_zero] at h
        exact zero_ne_one h
      by_contra hne
      have : FalseDirections.f (t • v) = 0 :=
        ite_eq_right fun h' => hne ((FalseDirections.on_ridge ht).mp h').2
      rw [this] at h
      exact zero_ne_one h
    rintro _ ⟨⟨t, rfl⟩, h⟩ _ ⟨⟨s, rfl⟩, h'⟩
    rw [key t h, key s h']
  · obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (FalseDirections.eventually_zero v))
    refine ⟨δ, hδ, fun t ht => ?_⟩
    rcases eq_or_ne t 0 with rfl | h0
    · rw [zero_smul, FalseDirections.f_zero]
    · exact h (by simpa using ht) h0
  · obtain ⟨n, hn, hn1⟩ := ((FalseDirections.points_tendsto.eventually
      (Metric.ball_mem_nhds 0 hε)).and (eventually_ge_atTop 1)).exists
    exact ⟨_, mem_ball_zero_iff.mp hn, FalseDirections.at_points hn1⟩

end Arche.Developments.StepThatVanished.Claim3
