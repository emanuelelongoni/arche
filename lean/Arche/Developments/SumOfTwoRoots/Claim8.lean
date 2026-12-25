import Arche.Lessons.First.W7Extensions.AlgebraicElements
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

namespace Arche.Developments.SumOfTwoRoots.Claim8

/-!
Certificate for the claim `m8` of `dev.fld.extensions.algebraic-elements.sum-of-two-roots`, stated
in the problem "One degree". The proof is the one of the solution, with `z ^ 360 = 1` and with the
field of the algebraic numbers. One degree is the angle `π / 180`.
-/

open Polynomial ComplexConjugate
open Arche.Lessons.First.W7Extensions

/-- The field of the algebraic numbers. -/
noncomputable abbrev numbers : IntermediateField ℚ ℂ := AlgebraicElements.field ℚ ℂ

/-- A real number is algebraic if it is algebraic as a complex number. -/
theorem real {x : ℝ} (h : (x : ℂ) ∈ numbers) : IsAlgebraic ℚ x :=
  (isAlgebraic_algebraMap_iff (R := ℚ) (S := ℝ) (A := ℂ) Complex.ofReal_injective).mp h

/-- `i` is an algebraic number. -/
theorem i_mem : Complex.I ∈ numbers :=
  ⟨X ^ 2 + C 1, X_pow_add_C_ne_zero two_pos 1, by simp⟩

/-- The conjugate satisfies the same equation. -/
theorem conj_mem {z : ℂ} (h : z ∈ numbers) : conj z ∈ numbers := by
  obtain ⟨p, p0, hp⟩ := h
  refine ⟨p, p0, ?_⟩
  have := aeval_algHom_apply (Complex.conjAe.toAlgHom.restrictScalars ℚ) z p
  rw [hp, map_zero] at this
  exact this

/-- The claim `m8`. -/
theorem certificate :
    IsAlgebraic ℚ (Real.cos (Real.pi / 180)) ∧ IsAlgebraic ℚ (Real.sin (Real.pi / 180)) ∧
    Real.cos (Real.pi / 180) ≠ 0 ∧ IsAlgebraic ℚ (Real.tan (Real.pi / 180)) ∧
    ∀ z : ℂ, IsAlgebraic ℚ z →
      IsAlgebraic ℚ (conj z) ∧ IsAlgebraic ℚ z.re ∧ IsAlgebraic ℚ ‖z‖ := by
  -- the number `z = cos 1° + i sin 1°`
  let t : ℝ := Real.pi / 180
  let z : ℂ := Complex.exp (t * Complex.I)
  have power : z ^ 360 = 1 := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    simp only [t]
    push_cast
    ring
  have hz : z ∈ numbers :=
    ⟨X ^ 360 - C 1, X_pow_sub_C_ne_zero (by norm_num) 1, by simp [power]⟩
  have inverse : z⁻¹ = Complex.exp (-t * Complex.I) := by
    rw [← Complex.exp_neg, neg_mul]
  have two : (2 : ℂ) ∈ numbers := ofNat_mem _ 2
  have cos : IsAlgebraic ℚ (Real.cos t) := by
    refine real ?_
    have e : ((Real.cos t : ℝ) : ℂ) = (z + z⁻¹) / 2 := by
      rw [inverse, Complex.ofReal_cos, Complex.cos]
    rw [e]
    exact div_mem (add_mem hz (inv_mem hz)) two
  have sin : IsAlgebraic ℚ (Real.sin t) := by
    refine real ?_
    have e : ((Real.sin t : ℝ) : ℂ) = (z - z⁻¹) / (2 * Complex.I) := by
      rw [inverse, eq_div_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero), Complex.ofReal_sin,
        Complex.sin]
      linear_combination (Complex.exp (-t * Complex.I) - Complex.exp (t * Complex.I)) *
        Complex.I_sq
    rw [e]
    exact div_mem (sub_mem hz (inv_mem hz)) (mul_mem two i_mem)
  have pos : 0 < Real.cos t := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> simp only [t] <;> linarith [Real.pi_pos]
  refine ⟨cos, sin, pos.ne', ?_, fun z hz => ?_⟩
  · rw [Real.tan_eq_sin_div_cos]
    exact (AlgebraicElements.field ℚ ℝ).div_mem sin cos
  · have hc : conj z ∈ numbers := conj_mem hz
    refine ⟨hc, real ?_, ?_⟩
    · rw [Complex.re_eq_add_conj]
      exact div_mem (add_mem hz hc) two
    · -- the square of the absolute value is the product with the conjugate
      refine IsAlgebraic.of_pow (n := 2) two_pos (real ?_)
      have e : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [e]
      exact mul_mem hz hc

end Arche.Developments.SumOfTwoRoots.Claim8
