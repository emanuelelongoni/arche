import Arche.Lessons.HardySpaces.Nehari
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Filter Topology Set Complex ComplexConjugate
open scoped ENNReal NNReal Real

namespace Arche.Lessons.HardySpaces.HilbertMatrix
noncomputable section

/-- The integral of the first step, by parts. -/
lemma parts {l : ℕ} (hl : l ≠ 0) :
    ∫ t in (0 : ℝ)..2 * π, I * (t - π) * exp (l * t * I) = 2 * π / l := by
  have l0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  have lI : (l : ℂ) * I ≠ 0 := mul_ne_zero l0 I_ne_zero
  have ce : Continuous fun t : ℝ => exp (l * t * I) := by fun_prop
  have dv (t : ℝ) : HasDerivAt (fun t : ℝ => exp (l * t * I) / (l * I)) (exp (l * t * I)) t := by
    have h : HasDerivAt (fun t : ℝ => (l : ℂ) * t * I) (l * I) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (l : ℂ)).mul_const I
    simpa [mul_div_assoc, div_self lI] using h.cexp.div_const (l * I)
  have du (t : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have top : exp (l * (2 * π : ℝ) * I) = 1 := by
    rw [show (l : ℂ) * (2 * π : ℝ) * I = l * (2 * π * I) by push_cast; ring]
    exact exp_nat_mul_two_pi_mul_I l
  have zero : ∫ t in (0 : ℝ)..2 * π, exp (l * t * I) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dv t) (ce.intervalIntegrable _ _), top]
    simp
  have by_parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * π)
    (fun t _ => du t) (fun t _ => dv t) (continuous_const.intervalIntegrable _ _)
    (ce.intervalIntegrable _ _)
  simp only [one_mul, intervalIntegral.integral_div, zero, top] at by_parts
  have e : ∀ t : ℝ, I * (t - π) * exp (l * t * I) = I * (t * exp (l * t * I)) - I * π * exp (l * t * I) :=
    fun t => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, zero, by_parts]
  push_cast
  field_simp
  simp

/-- Part (a) for a function with the given values. -/
lemma partA {φ : Circle → ℂ}
    (h : ∀ t ∈ Ico (0 : ℝ) (2 * π), φ (Circle.exp t) = I * (t - π) * exp (t * I)) (n : ℕ) :
    ∫ ζ : Circle, φ ζ * (ζ : ℂ) ^ n ∂m = 1 / (n + 1) := by
  have e : ∫ t in (0 : ℝ)..2 * π, φ (Circle.exp t) * (Circle.exp t : ℂ) ^ n =
      ∫ t in (0 : ℝ)..2 * π, I * (t - π) * exp ((n + 1 : ℕ) * t * I) := by
    refine intervalIntegral.integral_congr_ae ?_
    have : ∀ᵐ t : ℝ, t ≠ 2 * π := by simp [ae_iff, measure_singleton]
    filter_upwards [this] with t ht hm
    rw [uIoc_of_le (by positivity)] at hm
    rw [h t ⟨hm.1.le, lt_of_le_of_ne hm.2 ht⟩, Circle.coe_exp, mul_assoc (I * _), ← exp_natCast_mul,
      ← exp_add]
    congr 2
    push_cast; ring
  rw [integral_m, e, parts (Nat.succ_ne_zero n), real_smul]
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- The function `φ`. -/
def phi (ζ : Circle) : ℂ :=
  I * ((if 0 ≤ arg ζ then arg ζ else arg ζ + 2 * π : ℝ) - π) * ζ

lemma phi_exp {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (2 * π)) :
    phi (Circle.exp t) = I * (t - π) * exp (t * I) := by
  have : (if 0 ≤ arg (Circle.exp t) then arg (Circle.exp t) else arg (Circle.exp t) + 2 * π : ℝ) = t := by
    rcases le_or_gt t π with h | h
    · have a : arg (Circle.exp t) = t := by
        rw [Circle.coe_exp, arg_exp_mul_I, toIocMod_eq_self]
        exact ⟨by linarith [Real.pi_pos, ht.1], by linarith⟩
      rw [a, ite_eq_left ht.1]
    · have a : arg (Circle.exp t) = t - 2 * π := by
        rw [Circle.coe_exp, show (t : ℂ) * I = ((t - 2 * π : ℝ) : ℂ) * I + 2 * π * I by push_cast; ring,
          exp_add, exp_two_pi_mul_I, mul_one, arg_exp_mul_I, toIocMod_eq_self]
        exact ⟨by linarith, by linarith [ht.2, Real.pi_pos]⟩
      rw [a, ite_eq_right (by linarith [ht.2])]; ring
  rw [phi, this, Circle.coe_exp]

lemma phi_meas : Measurable phi := by
  have a : Measurable fun ζ : Circle => arg ζ := measurable_arg.comp Circle.measurable_coe
  have b : Measurable fun ζ : Circle => (if 0 ≤ arg ζ then arg ζ else arg ζ + 2 * π : ℝ) :=
    Measurable.ite (measurableSet_le measurable_const a) a (a.add_const _)
  exact (((measurable_ofReal.comp b).sub_const _).const_mul _).mul Circle.measurable_coe

lemma phi_le (ζ : Circle) : ‖phi ζ‖ ≤ π := by
  have l := neg_pi_lt_arg (ζ : ℂ)
  have u := arg_le_pi (ζ : ℂ)
  rw [phi, norm_mul, norm_mul, norm_I, one_mul, Circle.norm_coe, mul_one, ← ofReal_sub, norm_real,
    Real.norm_eq_abs, abs_le]
  split_ifs with h <;> constructor <;> linarith

/-- x.ana.hardy.hilbert-matrix.solution, parts (a) and (b). -/
theorem hilbertMatrix :
    (∃ φ : Circle → ℂ, ∀ t ∈ Ico (0 : ℝ) (2 * π), φ (Circle.exp t) = I * (t - π) * exp (t * I)) ∧
    (∀ φ : Circle → ℂ,
      (∀ t ∈ Ico (0 : ℝ) (2 * π), φ (Circle.exp t) = I * (t - π) * exp (t * I)) →
      ∀ n : ℕ, ∫ ζ : Circle, φ ζ * (ζ : ℂ) ^ n ∂m = 1 / (n + 1)) ∧
    ∀ (N : ℕ) (x y : ℕ → ℂ),
      ‖∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), x j * y k / (j + k + 1)‖ ≤
        π * √(∑ j ∈ Finset.range (N + 1), ‖x j‖ ^ 2) * √(∑ k ∈ Finset.range (N + 1), ‖y k‖ ^ 2) := by
  refine ⟨⟨phi, fun t ht => phi_exp ht⟩, fun φ h n => partA h n, fun N x y => ?_⟩
  have h := (Nehari.nehari (fun n => 1 / ((n : ℂ) + 1)) Real.pi_pos.le).mpr
    ⟨phi, MemLp.of_bound phi_meas.aestronglyMeasurable π (ae_of_all _ phi_le),
      (eLpNorm_le_of_ae_bound phi_meas.aestronglyMeasurable (ae_of_all _ phi_le)).trans (by simp),
      partA fun t ht => phi_exp ht⟩ N x y
  convert h using 6
  push_cast; ring

end
end Arche.Lessons.HardySpaces.HilbertMatrix
