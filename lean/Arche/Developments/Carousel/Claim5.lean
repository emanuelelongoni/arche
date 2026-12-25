import Arche.Lessons.First.W5Operators.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.ana.operators.exponential.carousel`: the note "Another way to
the only solution".

A motion is a function from the real line to the space. `exp A` is the sum of the series `∑ Aᵏ/k!`.
-/

namespace Arche.Developments.Carousel.Claim5

open Finset MeasureTheory
open scoped Nat
open Arche.Lessons.First.W5Operators.Exponential

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedSpace ℝ V]

/-- The corrected motion `(Sx)(t) = p + ∫₀ᵗ A x(s) ds`. -/
noncomputable def correct (A : V →L[𝕜] V) (p : V) (x : ℝ → V) (t : ℝ) : V :=
  p + ∫ s in (0 : ℝ)..t, A (x s)

variable [IsScalarTower ℝ 𝕜 V] [CompleteSpace V]

/-- One correction of a partial sum gives the next one. -/
theorem correct_sum (A : V →L[𝕜] V) (p : V) (n : ℕ) :
    correct A p (fun t : ℝ => ∑ k ∈ range (n + 1), (t ^ k / k !) • (A ^ k) p)
      = fun t : ℝ => ∑ k ∈ range (n + 2), (t ^ k / k !) • (A ^ k) p := by
  funext t
  have h : ∀ s : ℝ, A (∑ k ∈ range (n + 1), (s ^ k / k !) • (A ^ k) p)
      = ∑ k ∈ range (n + 1), (s ^ k / k !) • (A ^ (k + 1)) p := fun s => by
    rw [map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul,
      pow_succ', mul_apply_eq_comp]
  rw [correct, sum_range_succ']
  simp only [h]
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _, add_comm]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_div, integral_pow,
      Nat.factorial_succ]
    congr 1
    push_cast
    field_simp
    simp
  · simp

/-- The claim `m5`. -/
theorem certificate (A : V →L[𝕜] V) (p : V) :
    -- `n` corrections of the motion that stands still at `p`
    (∀ n : ℕ, (correct A p)^[n] (fun _ => p)
      = fun t : ℝ => ∑ k ∈ range (n + 1), (t ^ k / k !) • (A ^ k) p) ∧
    -- the first two
    (correct A p (fun _ => p) = fun t => p + t • A p) ∧
    (correct A p (correct A p fun _ => p) = fun t => p + t • A p + (t ^ 2 / 2) • (A ^ 2) p) ∧
    -- these are the partial sums of the series of `e^(tA) p`
    ∀ t : ℝ, HasSum (fun k : ℕ => (t ^ k / k !) • (A ^ k) p) (exp ((t : 𝕜) • A) p) := by
  have main : ∀ n : ℕ, (correct A p)^[n] (fun _ => p)
      = fun t : ℝ => ∑ k ∈ range (n + 1), (t ^ k / k !) • (A ^ k) p := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, correct_sum]
  refine ⟨main, ?_, ?_, fun t => ?_⟩
  · have h := main 1
    simpa [sum_range_succ] using h
  · have h := main 2
    simpa [sum_range_succ] using h
  · refine ((ContinuousLinearMap.apply 𝕜 V p).hasSum (hasSum_exp ((t : 𝕜) • A))).congr_fun
      fun k => ?_
    rw [term_smul]
    simp only [ContinuousLinearMap.apply_apply, term, _root_.smul_apply]
    rw [div_eq_mul_inv, mul_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜) ((k ! : ℝ)⁻¹)]
    simp

end Arche.Developments.Carousel.Claim5
