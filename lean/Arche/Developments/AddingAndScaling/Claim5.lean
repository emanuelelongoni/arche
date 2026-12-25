import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

namespace Arche.Developments.AddingAndScaling.Claim5

open Complex

/-!
Certificate for the claim `m5` of `dev.lin.spaces.laws.adding-and-scaling`, stated in the section
"Fewer scalars" and in its picture.

The complex numbers are a vector space over themselves and over the real numbers; in both cases
the scaling is multiplication.
-/

/-- The claim `m5`. -/
theorem certificate :
    -- over the complex numbers every number is a multiple of 1, and of `1 + i/2`
    (∀ z : ℂ, ∃ c : ℂ, z = c • (1 : ℂ)) ∧
    (∀ z : ℂ, ∃ c : ℂ, z = c • (1 + I / 2)) ∧
    -- over the real numbers the multiples of 1 are exactly the real numbers
    {z : ℂ | ∃ r : ℝ, z = r • (1 : ℂ)} = Set.range ((↑) : ℝ → ℂ) ∧
    -- these are a subspace over the real numbers, but not over the complex numbers
    (∃ U : Submodule ℝ ℂ, (U : Set ℂ) = Set.range ((↑) : ℝ → ℂ)) ∧
    (¬ ∃ U : Submodule ℂ ℂ, (U : Set ℂ) = Set.range ((↑) : ℝ → ℂ)) ∧
    -- over the real numbers `i(1 + i/2)` is not a multiple of `1 + i/2`
    (¬ ∃ r : ℝ, I * (1 + I / 2) = r • (1 + I / 2)) := by
  have hne : (1 + I / 2 : ℂ) ≠ 0 := by
    intro h
    simpa using congrArg re h
  have hset : {z : ℂ | ∃ r : ℝ, z = r • (1 : ℂ)} = Set.range ((↑) : ℝ → ℂ) := by
    ext z
    simp [eq_comm]
  refine ⟨fun z => ⟨z, by simp⟩, fun z => ⟨z / (1 + I / 2), ?_⟩, hset, ?_, ?_, ?_⟩
  · rw [smul_eq_mul, div_mul_cancel₀ _ hne]
  · refine ⟨Submodule.span ℝ {1}, ?_⟩
    ext z
    simp [Submodule.mem_span_singleton]
  · rintro ⟨U, hU⟩
    have h1 : (1 : ℂ) ∈ (U : Set ℂ) := hU ▸ ⟨1, by simp⟩
    have h2 : I • (1 : ℂ) ∈ (U : Set ℂ) := U.smul_mem I h1
    rw [hU] at h2
    obtain ⟨r, hr⟩ := h2
    simpa using congrArg im hr
  · rintro ⟨r, hr⟩
    have h1 := congrArg re hr
    have h2 := congrArg im hr
    simp at h1 h2
    linarith

end Arche.Developments.AddingAndScaling.Claim5
