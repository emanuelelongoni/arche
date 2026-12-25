import Arche.Developments.StepThatVanished.Basic
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.ana.linearise.derivative.step-that-vanished`, stated in the
section "Products keep their order", in the pause on the inverse and its margin note.

The argument needs only a complete normed algebra `R`. The bounded linear maps of a Banach space and
the square matrices are such algebras. `Ring.inverse X` is the inverse of an invertible `X`. That the
invertible elements form an open set on which the inverse is continuous is cited from Mathlib, as the
page cites `ana.contract.perturbation`. Mathlib's derivative of the inverse is not used.
-/

namespace Arche.Developments.StepThatVanished.Claim6

open Arche.Lessons.First.W5Linearise Arche.Lessons.First.W5Linearise.Basic
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open Filter Topology

/-- The identity of the margin note, in any ring, for an inverse `B` of `A` and `C` of `A + H`. -/
theorem identity {R : Type*} [Ring R] {A H B C : R} (hB : A * B = 1) (hC : C * (A + H) = 1) :
    C - B + B * H * B = (B - C) * H * B := by
  have h : C * H * B = B - C := by
    calc C * H * B = C * (A + H) * B - C * (A * B) := by noncomm_ring
      _ = B - C := by rw [hC, hB, one_mul, mul_one]
  rw [sub_mul, sub_mul, h]
  abel

section
variable {𝕜 R : Type*} [RCLike 𝕜] [NormedRing R] [NormedAlgebra 𝕜 R]

/-- If the inverse has a derivative `L` at `A`, the product rule for `X · X⁻¹ = 1` gives it. That the
set of the invertible elements is open is used for the uniqueness of the derivative of `1`. -/
theorem formula [CompleteSpace R] {A : R} (hA : IsUnit A) {L : R →L[𝕜] R}
    (h : IsDerivOn 𝕜 {X | IsUnit X} Ring.inverse A L) (H : R) :
    H * Ring.inverse A + A * L H = 0 ∧ L H = -(Ring.inverse A * H * Ring.inverse A) := by
  obtain ⟨D, hD, h'⟩ := StepThatVanished.Basic.mul_deriv
    (StepThatVanished.Basic.id_deriv (U := {X | IsUnit X}) (a := A)) h
  have hc : IsDerivOn 𝕜 {X | IsUnit X}
      (fun X : R => X * Ring.inverse X) A (0 : R →L[𝕜] R) := by
    intro ε hε
    refine ⟨1, one_pos, fun K _ hK => ?_⟩
    have e1 : (A + K) * Ring.inverse (A + K) = 1 := Ring.mul_inverse_cancel _ hK
    have e2 : A * Ring.inverse A = 1 := Ring.mul_inverse_cancel _ hA
    change ‖(A + K) * Ring.inverse (A + K) - A * Ring.inverse A - 0‖ ≤ ε * ‖K‖
    rw [e1, e2, sub_self, sub_zero, norm_zero]
    positivity
  have h0 : D = 0 := unique (Units.isOpen (R := R)) hA h' hc
  have zero : H * Ring.inverse A + A * L H = 0 := by
    have := hD H
    rw [h0] at this
    exact this.symm
  refine ⟨zero, ?_⟩
  have hl := Ring.inverse_mul_cancel A hA
  calc L H = Ring.inverse A * (H * Ring.inverse A + A * L H)
        - Ring.inverse A * H * Ring.inverse A + (1 - Ring.inverse A * A) * L H := by noncomm_ring
    _ = _ := by rw [zero, hl]; simp

/-- The inverse is differentiable: the bracket in the error tends to `0`. -/
theorem derivative [CompleteSpace R] {A : R} (hA : IsUnit A) :
    ∃ L : R →L[𝕜] R, (∀ H, L H = -(Ring.inverse A * H * Ring.inverse A)) ∧
      IsDerivOn 𝕜 {X | IsUnit X} Ring.inverse A L := by
  refine ⟨-ContinuousLinearMap.mulLeftRight 𝕜 R (Ring.inverse A) (Ring.inverse A),
    fun H => rfl, fun ε hε => ?_⟩
  have cont : ContinuousAt Ring.inverse A := by
    obtain ⟨u, rfl⟩ := hA
    exact NormedRing.inverse_continuousAt u
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp cont (ε / (‖Ring.inverse A‖ + 1)) (by positivity)
  refine ⟨δ, hδ, fun H hH hu => ?_⟩
  have small := h (x := A + H) (by simpa [dist_eq_norm] using hH)
  rw [dist_eq_norm, norm_sub_rev] at small
  change ‖Ring.inverse (A + H) - Ring.inverse A - -(Ring.inverse A * H * Ring.inverse A)‖ ≤ _
  rw [sub_neg_eq_add,
    identity (Ring.mul_inverse_cancel A hA) (Ring.inverse_mul_cancel (A + H) hu)]
  calc ‖(Ring.inverse A - Ring.inverse (A + H)) * H * Ring.inverse A‖
      ≤ ‖Ring.inverse A - Ring.inverse (A + H)‖ * ‖H‖ * ‖Ring.inverse A‖ :=
        (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ ε / (‖Ring.inverse A‖ + 1) * ‖H‖ * (‖Ring.inverse A‖ + 1) := by
        gcongr
        linarith
    _ = ε * ‖H‖ := by field_simp

end

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra in
/-- The case of the square matrices, for any norm on them. -/
theorem matrices {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {N : Matrix (Fin n) (Fin n) 𝕜 → ℝ}
    (hN : IsNorm 𝕜 N) {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) :
    OpenFor N {X : Matrix (Fin n) (Fin n) 𝕜 | IsUnit X} ∧
    ∃ L : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] Matrix (Fin n) (Fin n) 𝕜,
      (∀ H, L H = -(A⁻¹ * H * A⁻¹)) ∧ IsDerivFor N N {X | IsUnit X} (fun X => X⁻¹) A L := by
  have : CompleteSpace (Matrix (Fin n) (Fin n) 𝕜) := FiniteDimensional.completeSpace 𝕜 _
  obtain ⟨L, hL, h⟩ := derivative (𝕜 := 𝕜) hA
  have e : (fun X : Matrix (Fin n) (Fin n) 𝕜 => X⁻¹) = Ring.inverse :=
    funext Matrix.nonsing_inv_eq_ringInverse
  refine ⟨StepThatVanished.Basic.open_any_norm hN Units.isOpen, L, fun H => ?_, ?_⟩
  · rw [Matrix.nonsing_inv_eq_ringInverse]
    exact hL H
  · rw [e]
    exact StepThatVanished.Basic.deriv_any_norm hN h

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra in
/-- The formula by the product rule for the square matrices, for any norm on them. -/
theorem matrices_formula {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {N : Matrix (Fin n) (Fin n) 𝕜 → ℝ}
    (hN : IsNorm 𝕜 N) {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A)
    {L : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] Matrix (Fin n) (Fin n) 𝕜}
    (h : IsDerivFor N N {X | IsUnit X} (fun X => X⁻¹) A L) (H : Matrix (Fin n) (Fin n) 𝕜) :
    H * A⁻¹ + A * L H = 0 ∧ L H = -(A⁻¹ * H * A⁻¹) := by
  have : CompleteSpace (Matrix (Fin n) (Fin n) 𝕜) := FiniteDimensional.completeSpace 𝕜 _
  have e := equivalent_of_finite (𝕜 := 𝕜) hN isNorm_norm
  obtain ⟨B, rfl, hB⟩ := isDerivFor_norm.mp (isDerivFor_of_equivalent hN.nonneg e e h)
  have inv : (fun X : Matrix (Fin n) (Fin n) 𝕜 => X⁻¹) = Ring.inverse :=
    funext Matrix.nonsing_inv_eq_ringInverse
  rw [inv] at hB
  rw [Matrix.nonsing_inv_eq_ringInverse]
  exact formula hA hB H

/-- The claim `m6`. -/
theorem certificate :
    -- the identity of the margin note
    (∀ (R : Type*) [Ring R] (A H B C : R), A * B = 1 ∧ B * A = 1 →
      (A + H) * C = 1 ∧ C * (A + H) = 1 → C - B + B * H * B = (B - C) * H * B) ∧
    -- bounded linear maps of a Banach space `V` (which may be `{0}`)
    (∀ (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V]
      (A : V →L[𝕜] V), IsUnit A →
      (A * Ring.inverse A = 1 ∧ Ring.inverse A * A = 1) ∧
      IsOpen {X : V →L[𝕜] V | IsUnit X} ∧
      (∃ L : (V →L[𝕜] V) →L[𝕜] (V →L[𝕜] V),
        (∀ H, L H = -(Ring.inverse A * H * Ring.inverse A)) ∧
        IsDerivOn 𝕜 {X | IsUnit X} Ring.inverse A L) ∧
      -- if only the differentiability is assumed, the product rule gives the same formula
      ∀ L : (V →L[𝕜] V) →L[𝕜] (V →L[𝕜] V), IsDerivOn 𝕜 {X | IsUnit X} Ring.inverse A L →
        ∀ H, H * Ring.inverse A + A * L H = 0 ∧
          L H = -(Ring.inverse A * H * Ring.inverse A)) ∧
    -- square matrices, with any norm
    (∀ (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (N : Matrix (Fin n) (Fin n) 𝕜 → ℝ), IsNorm 𝕜 N →
      ∀ A : Matrix (Fin n) (Fin n) 𝕜, IsUnit A →
        (A * A⁻¹ = 1 ∧ A⁻¹ * A = 1) ∧
        OpenFor N {X : Matrix (Fin n) (Fin n) 𝕜 | IsUnit X} ∧
        (∃ L : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] Matrix (Fin n) (Fin n) 𝕜,
          (∀ H, L H = -(A⁻¹ * H * A⁻¹)) ∧
          IsDerivFor N N {X | IsUnit X} (fun X => X⁻¹) A L) ∧
        -- if only the differentiability is assumed, the product rule gives the same formula
        ∀ L : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] Matrix (Fin n) (Fin n) 𝕜,
          IsDerivFor N N {X | IsUnit X} (fun X => X⁻¹) A L →
            ∀ H, H * A⁻¹ + A * L H = 0 ∧ L H = -(A⁻¹ * H * A⁻¹)) :=
  ⟨fun _ _ _ _ _ _ hB hC => identity hB.1 hC.2,
    fun _ _ _ _ _ _ A hA => ⟨⟨Ring.mul_inverse_cancel A hA, Ring.inverse_mul_cancel A hA⟩,
      Units.isOpen, derivative hA, fun _ h => formula hA h⟩,
    fun _ _ _ _ hN A hA =>
      have hd := (Matrix.isUnit_iff_isUnit_det A).mp hA
      ⟨⟨Matrix.mul_nonsing_inv A hd, Matrix.nonsing_inv_mul A hd⟩, (matrices hN hA).1,
        (matrices hN hA).2, fun _ h => matrices_formula hN hA h⟩⟩

end Arche.Developments.StepThatVanished.Claim6
