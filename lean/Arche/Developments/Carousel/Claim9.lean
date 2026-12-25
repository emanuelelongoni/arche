import Arche.Developments.Carousel.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m9` of `dev.ana.operators.exponential.carousel`: the third part of the
problem "A little of each".

`exp A` is the sum of the series `∑ Aᵏ/k!`, and `(n : 𝕜)⁻¹ • A` is `A/n`. It is not assumed that `A`
and `B` commute.
-/

namespace Arche.Developments.Carousel.Claim9

open Filter Topology
open Arche.Lessons.First.W5Operators.Exponential
open Arche.Developments.Carousel.Basic

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V]

/-- Both maps are close to `1 + (A+B)/n`, so they are close to each other. -/
theorem norm_sub_le (A B : V →L[𝕜] V) {n : ℕ} (hn : 1 ≤ n) :
    ‖exp ((n : 𝕜)⁻¹ • A) * exp ((n : 𝕜)⁻¹ • B) - exp ((n : 𝕜)⁻¹ • (A + B))‖
      ≤ 2 * ((‖A‖ + ‖B‖) ^ 2 / n ^ 2 * Real.exp (‖A‖ + ‖B‖)) := by
  have h1 := norm_exp_mul_exp_sub_le ((n : 𝕜)⁻¹ • A) ((n : 𝕜)⁻¹ • B)
  rw [← smul_add, norm_inv_smul, norm_inv_smul, ← add_div] at h1
  have h2 := norm_exp_sub_le ((n : 𝕜)⁻¹ • (A + B))
  rw [norm_inv_smul, sub_sub] at h2
  have r1 := h1.trans (exp_rest_div (by positivity) hn)
  have r2 : _ ≤ (‖A‖ + ‖B‖) ^ 2 / n ^ 2 * Real.exp (‖A‖ + ‖B‖) :=
    (h2.trans (exp_rest_div (norm_nonneg _) hn)).trans (by gcongr <;> exact norm_add_le A B)
  rw [← sub_sub_sub_cancel_right _ _ (1 + (n : 𝕜)⁻¹ • (A + B)), two_mul]
  exact (_root_.norm_sub_le _ _).trans (add_le_add r1 r2)

/-- The distance of the powers. -/
theorem norm_turns_sub_le (A B : V →L[𝕜] V) {n : ℕ} (hn : 1 ≤ n) :
    ‖(exp ((n : 𝕜)⁻¹ • A) * exp ((n : 𝕜)⁻¹ • B)) ^ n - exp (A + B)‖
      ≤ 2 * (‖A‖ + ‖B‖) ^ 2 * Real.exp (2 * (‖A‖ + ‖B‖)) / n := by
  have hS : ‖exp ((n : 𝕜)⁻¹ • A) * exp ((n : 𝕜)⁻¹ • B)‖ ≤ Real.exp ((‖A‖ + ‖B‖) / n) := by
    refine (norm_mul_le _ _).trans ((mul_le_mul (norm_exp_le _) (norm_exp_le _) (norm_nonneg _)
      (Real.exp_pos _).le).trans_eq ?_)
    rw [norm_inv_smul, norm_inv_smul, ← Real.exp_add, add_div]
  have hT : ‖exp ((n : 𝕜)⁻¹ • (A + B))‖ ≤ Real.exp ((‖A‖ + ‖B‖) / n) := by
    refine (norm_exp_le _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_inv_smul]
    gcongr
    exact norm_add_le A B
  have := powers_close (by positivity) hn hS hT (norm_sub_le A B hn)
  rwa [exp_div_pow _ hn] at this

/-- The claim `m9`. -/
theorem certificate (A B : V →L[𝕜] V) :
    -- one short turn of each differs from the exponential of `(A+B)/n` by at most `2c²/n² e^c`
    (∀ n : ℕ, 1 ≤ n →
      ‖exp ((n : 𝕜)⁻¹ • A) * exp ((n : 𝕜)⁻¹ • B) - exp ((n : 𝕜)⁻¹ • (A + B))‖
        ≤ 2 * ((‖A‖ + ‖B‖) ^ 2 / n ^ 2 * Real.exp (‖A‖ + ‖B‖))) ∧
    -- `n` turns
    (∀ n : ℕ, 1 ≤ n →
      ‖(exp ((n : 𝕜)⁻¹ • A) * exp ((n : 𝕜)⁻¹ • B)) ^ n - exp (A + B)‖
        ≤ 2 * (‖A‖ + ‖B‖) ^ 2 * Real.exp (2 * (‖A‖ + ‖B‖)) / n) ∧
    -- the limit, in the norm
    Tendsto (fun n : ℕ => (exp ((n : 𝕜)⁻¹ • A) * exp ((n : 𝕜)⁻¹ • B)) ^ n) atTop
      (𝓝 (exp (A + B))) :=
  ⟨fun _ hn => norm_sub_le A B hn, fun _ hn => norm_turns_sub_le A B hn,
    tendsto_of_le_div fun _ hn => norm_turns_sub_le A B hn⟩

end Arche.Developments.Carousel.Claim9
