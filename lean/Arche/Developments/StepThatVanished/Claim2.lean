import Arche.Developments.StepThatVanished.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m2` of `dev.ana.linearise.derivative.step-that-vanished`, stated in the
section "Sort by size".
-/

namespace Arche.Developments.StepThatVanished.Claim2

open Arche.Lessons.First.W5Linearise Arche.Lessons.First.W5Linearise.Basic
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)

/-- The claim `m2`, for real or complex matrices and any norm `N`. The rule `H ↦ AH + HA` is linear,
and it is the derivative of the square at `A`: it is bounded, and the error is `H²`. -/
theorem certificate (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (N : Matrix (Fin n) (Fin n) 𝕜 → ℝ)
    (hN : IsNorm 𝕜 N) (A : Matrix (Fin n) (Fin n) 𝕜) :
    (∀ H, (A + H) ^ 2 = A ^ 2 + A * H + H * A + H ^ 2) ∧
    (∃ C : ℝ, ∀ H, N (H ^ 2) ≤ C * N H ^ 2) ∧
    ∃ L : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] Matrix (Fin n) (Fin n) 𝕜,
      (∀ H, L H = A * H + H * A) ∧ IsDerivFor N N Set.univ (fun X => X ^ 2) A L := by
  have expand : ∀ H, (A + H) ^ 2 = A ^ 2 + A * H + H * A + H ^ 2 := fun H => by noncomm_ring
  obtain ⟨C, hC⟩ := Product.matrices hN hN hN
  have hC' : ∀ S T, N (S * T) ≤ |C| * N S * N T := fun S T => (hC S T).trans (by
    have := hN.nonneg S
    have := hN.nonneg T
    gcongr
    exact le_abs_self C)
  refine ⟨expand, ⟨|C|, fun H => ?_⟩,
    LinearMap.mulLeft 𝕜 A + LinearMap.mulRight 𝕜 A, fun H => rfl, ⟨2 * |C| * N A, fun H => ?_⟩, ?_⟩
  · rw [pow_two, pow_two, ← mul_assoc]
    exact hC' H H
  · calc N (A * H + H * A) ≤ N (A * H) + N (H * A) := hN.add_le _ _
      _ ≤ |C| * N A * N H + |C| * N H * N A := add_le_add (hC' _ _) (hC' _ _)
      _ = 2 * |C| * N A * N H := by ring
  · -- the error is `H²`, and `|C| N H ≤ ε` for small `H`
    intro ε hε
    refine ⟨ε / (|C| + 1), by positivity, fun H hH _ => ?_⟩
    have e : (A + H) ^ 2 - A ^ 2 - (LinearMap.mulLeft 𝕜 A + LinearMap.mulRight 𝕜 A) H = H * H := by
      change (A + H) ^ 2 - A ^ 2 - (A * H + H * A) = H * H
      noncomm_ring
    change N ((A + H) ^ 2 - A ^ 2 - (LinearMap.mulLeft 𝕜 A + LinearMap.mulRight 𝕜 A) H) ≤ _
    rw [e]
    refine (hC' H H).trans (mul_le_mul_of_nonneg_right ?_ (hN.nonneg H))
    have h1 := (lt_div_iff₀ (by positivity)).mp hH
    nlinarith [hN.nonneg H]

end Arche.Developments.StepThatVanished.Claim2
