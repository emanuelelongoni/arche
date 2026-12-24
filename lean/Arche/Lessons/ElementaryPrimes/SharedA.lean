import Arche.Lessons.ElementaryPrimes.MangoldtSums
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.NumberTheory.AbelSummation

/-! The remainder in the count of the primes, its integrability and two changes of variables. -/

namespace Arche.Lessons.ElementaryPrimes.SharedA
open Finset Real MeasureTheory
open Arche.Lessons.ElementaryPrimes.Defs
open scoped ArithmeticFunction.vonMangoldt Chebyshev

/-- The remainder `R(x) = ψ(x) - x`. -/
noncomputable def R (x : ℝ) : ℝ := ψ x - x

/-- The relative remainder on the logarithmic scale. -/
noncomputable def V (ξ : ℝ) : ℝ := exp (-ξ) * ψ (exp ξ) - 1

lemma R_exp (ξ : ℝ) : R (exp ξ) = exp ξ * V ξ := by
  unfold R V
  have : exp ξ * exp (-ξ) = 1 := by rw [← exp_add]; simp
  linear_combination (-ψ (exp ξ)) * this

lemma abs_R_exp (ξ : ℝ) : |R (exp ξ)| = exp ξ * |V ξ| := by
  rw [R_exp, abs_mul, abs_of_pos (exp_pos _)]

lemma V_lower (ξ : ℝ) : -1 ≤ V ξ := by
  have := mul_nonneg (exp_pos (-ξ)).le (Chebyshev.psi_nonneg (exp ξ))
  unfold V; linarith

lemma V_upper {ξ : ℝ} (h : 0 ≤ ξ) : V ξ ≤ 4 := by
  have a := mul_le_mul_of_nonneg_left (MangoldtSums.psi_le (one_le_exp h)) (exp_pos (-ξ)).le
  have : exp ξ * exp (-ξ) = 1 := by rw [← exp_add]; simp
  unfold V; nlinarith

lemma abs_V_le {ξ : ℝ} (h : 0 ≤ ξ) : |V ξ| ≤ 4 :=
  abs_le.mpr ⟨by linarith [V_lower ξ], V_upper h⟩

lemma V_integrable (a b : ℝ) : IntervalIntegrable V volume a b := by
  have m : Monotone fun ξ => ψ (exp ξ) := Chebyshev.psi_mono.comp exp_monotone
  exact (m.intervalIntegrable.continuousOn_mul (by fun_prop)).sub (by simp)

lemma abs_V_integrable (a b : ℝ) : IntervalIntegrable (fun ξ => |V ξ|) volume a b :=
  (V_integrable a b).abs

lemma exp_image {b : ℝ} : exp '' Set.Icc 0 b = Set.Icc 1 (exp b) := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨one_le_exp hu.1, exp_le_exp.mpr hu.2⟩
  · rintro ⟨h₁, h₂⟩
    have t0 : 0 < t := by linarith
    exact ⟨log t, ⟨log_nonneg h₁, (log_le_iff_le_exp t0).mpr h₂⟩, exp_log t0⟩

/-- The substitution `t = e^η`. -/
lemma subst_exp (f : ℝ → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ∫ t in (1 : ℝ)..exp b, f t = ∫ η in (0 : ℝ)..b, exp η * f (exp η) := by
  rw [intervalIntegral.integral_of_le (one_le_exp hb), intervalIntegral.integral_of_le hb,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, ← exp_image,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
      (fun u _ => (hasDerivAt_exp u).hasDerivWithinAt) exp_injective.injOn]
  simp

/-- The substitution `t = e^(b-η)`. -/
lemma subst_reflect (f : ℝ → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ∫ t in (1 : ℝ)..exp b, f t = ∫ η in (0 : ℝ)..b, exp (b - η) * f (exp (b - η)) := by
  rw [subst_exp f hb,
    intervalIntegral.integral_comp_sub_left (fun η => exp η * f (exp η)) b]
  simp

end Arche.Lessons.ElementaryPrimes.SharedA
