import Arche.Developments.Carousel.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m8` of `dev.ana.operators.exponential.carousel`: the first two parts of the
problem "A little of each".

`exp A` is the sum of the series `∑ Aᵏ/k!`, and `(n : 𝕜)⁻¹ • A` is `A/n`.
-/

namespace Arche.Developments.Carousel.Claim8

open Finset Filter Topology
open Arche.Lessons.First.W5Operators.Exponential
open Arche.Developments.Carousel.Basic

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V]

/-- The distance of `(1 + A/n)ⁿ` and `e^A`. -/
theorem norm_step_sub_le (A : V →L[𝕜] V) {c : ℝ} (hA : ‖A‖ ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    ‖(1 + (n : 𝕜)⁻¹ • A) ^ n - exp A‖ ≤ c ^ 2 * Real.exp (2 * c) / n := by
  have hc : 0 ≤ c := (norm_nonneg A).trans hA
  have small : ‖(n : 𝕜)⁻¹ • A‖ ≤ c / n := by rw [norm_inv_smul]; gcongr
  have hS : ‖exp ((n : 𝕜)⁻¹ • A)‖ ≤ Real.exp (c / n) :=
    (norm_exp_le _).trans (Real.exp_le_exp.2 small)
  have hT : ‖1 + (n : 𝕜)⁻¹ • A‖ ≤ Real.exp (c / n) := by
    refine (norm_add_le _ _).trans ((add_le_add norm_one_le small).trans ?_)
    linarith [Real.add_one_le_exp (c / n)]
  have h : ‖exp ((n : 𝕜)⁻¹ • A) - (1 + (n : 𝕜)⁻¹ • A)‖ ≤ 1 * (c ^ 2 / n ^ 2 * Real.exp c) := by
    have h1 := norm_exp_sub_le ((n : 𝕜)⁻¹ • A)
    rw [norm_inv_smul, sub_sub] at h1
    refine h1.trans ((exp_rest_div (norm_nonneg A) hn).trans ?_)
    rw [one_mul]
    gcongr
  have := powers_close hc hn hS hT h
  rwa [exp_div_pow A hn, one_mul, norm_sub_rev] at this

/-- The claim `m8`. -/
theorem certificate :
    -- part 1: exchange one factor at a time
    (∀ (S T : V →L[𝕜] V) (n : ℕ),
      ∑ k ∈ range n, S ^ k * (S - T) * T ^ (n - 1 - k) = S ^ n - T ^ n) ∧
    (∀ (S T : V →L[𝕜] V) (c : ℝ) (n : ℕ), 0 ≤ c → 1 ≤ n →
      ‖S‖ ≤ Real.exp (c / n) → ‖T‖ ≤ Real.exp (c / n) →
      ‖S ^ n - T ^ n‖ ≤ n * Real.exp c * ‖S - T‖) ∧
    -- the inequality for numbers
    (∀ s : ℝ, 0 ≤ s → 0 ≤ Real.exp s - 1 - s ∧ Real.exp s - 1 - s ≤ s ^ 2 * Real.exp s) ∧
    -- part 2: the distance, for every number `c ≥ ‖A‖`, and the limit
    (∀ (A : V →L[𝕜] V) (c : ℝ), ‖A‖ ≤ c → ∀ n : ℕ, 1 ≤ n →
      ‖(1 + (n : 𝕜)⁻¹ • A) ^ n - exp A‖ ≤ c ^ 2 * Real.exp (2 * c) / n) ∧
    ∀ A : V →L[𝕜] V, Tendsto (fun n : ℕ => (1 + (n : 𝕜)⁻¹ • A) ^ n) atTop (𝓝 (exp A)) :=
  ⟨telescope, fun _ _ _ _ hc hn hS hT => norm_pow_sub_pow_le hc hn hS hT, fun _ => exp_rest,
    fun A _ hA _ hn => norm_step_sub_le A hA hn,
    fun A => tendsto_of_le_div fun _ hn => norm_step_sub_le A le_rfl hn⟩

end Arche.Developments.Carousel.Claim8
