import Arche.Developments.PercentsAdd.Basic
import Arche.Lessons.First.W5Linearise.Powers
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false

namespace Arche.Developments.PercentsAdd.Claim7

/-!
Certificate for the claim `m7` of `dev.ana.linearise.determinant.percents-add`, stated in the problem
"The logarithm of a volume". The derivatives are taken in the space of matrices with its usual
topology, which every norm gives.
-/

open Finset
open Arche.Lessons.First.W5Linearise

variable {n : ℕ}

open scoped Matrix.Norms.Operator in
theorem logarithm {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℝ => Real.log |X.det|) L A ∧
      ∀ H, L H = (A⁻¹ * H).trace := by
  obtain ⟨L, hL, h⟩ := matrix_at_invertible hA
  have hd : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).1 hA).ne_zero
  refine ⟨A.det⁻¹ • L, ?_, fun H => ?_⟩
  · simp only [Real.log_abs]
    exact hL.log hd
  · change A.det⁻¹ * L H = _
    rw [h, inv_mul_cancel_left₀ hd]

open scoped Matrix.Norms.Operator in
theorem power {m : ℕ} (hm : 1 ≤ m) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ,
      HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℝ => X ^ m) L A ∧
      (∀ H, L H = ∑ j ∈ range m, A ^ j * H * A ^ (m - 1 - j)) ∧
      ∀ H, (L H).trace = m * (A ^ (m - 1) * H).trace :=
  ⟨Powers.D m A, Powers.derivative hm A, Powers.D_apply m A, Powers.trace_D AlgEquiv.refl m A⟩

/-- The claim `m7`. -/
theorem certificate :
    -- the logarithm of the volume
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsUnit A →
      ∃ L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ,
        HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℝ => Real.log |X.det|) L A ∧
        ∀ H, L H = (A⁻¹ * H).trace) ∧
    -- the power, and its derivative under the trace
    (∀ (n m : ℕ), 1 ≤ m → ∀ A : Matrix (Fin n) (Fin n) ℝ,
      ∃ L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ,
        HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℝ => X ^ m) L A ∧
        (∀ H, L H = ∑ j ∈ range m, A ^ j * H * A ^ (m - 1 - j)) ∧
        ∀ H, (L H).trace = m * (A ^ (m - 1) * H).trace) ∧
    -- without the trace the rule for numbers can fail, here for `m = 2`
    ∃ A H : Matrix (Fin 2) (Fin 2) ℝ,
      ∑ j ∈ range 2, A ^ j * H * A ^ (2 - 1 - j) ≠ (2 : ℝ) • (A ^ (2 - 1) * H) := by
  refine ⟨fun n A => logarithm, fun n m hm => power hm, !![0, 1; 0, 0], !![0, 0; 1, 0], fun h => ?_⟩
  have := congrFun (congrFun h 1) 1
  simp [sum_range_succ] at this

end Arche.Developments.PercentsAdd.Claim7
