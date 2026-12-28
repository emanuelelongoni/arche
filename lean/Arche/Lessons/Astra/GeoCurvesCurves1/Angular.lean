import Arche.Lessons.Astra.GeoCurvesCurves1.Shared

namespace Arche.Lessons.Astra.GeoCurvesCurves1.Angular
noncomputable section
open _root_.MeasureTheory Set Filter Topology Metric Complex ComplexConjugate Bornology
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoCurvesCurves1.Shared
open Arche.Lessons.EntirePaths.ResiduePaths Arche.Lessons.SecondProofs.Curves

variable {γ : ℝ → ℂ} {a b τ : ℝ} {w z : ℂ}

local notation "A" => Ioo (-π) π

def E (θ : ℝ) : ℂ := exp (θ * I)

@[simp] lemma unitE (θ : ℝ) : ‖E θ‖ = 1 := norm_exp_ofReal_mul_I θ

lemma mode {n : ℕ} (hn : n ≠ 0) : ∫ θ in A, E θ ^ n = 0 := by
  have h : (n : ℂ) * I ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) I_ne_zero
  have e (θ : ℝ) : E θ ^ n = exp ((n : ℂ) * I * θ) := by
    rw [E, ← exp_natCast_mul]
    congr 1; ring
  simp_rw [e]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_exp_mul_complex h, ofReal_neg,
    show (n : ℂ) * I * π = n * (π * I) by ring,
    show (n : ℂ) * I * -(π : ℂ) = n * -(π * I) by ring,
    exp_natCast_mul, exp_natCast_mul, exp_pi_mul_I, exp_neg_pi_mul_I, sub_self, zero_div]

/-- A uniform geometric bound justifies integrating all modes separately. -/
lemma sumMode (c d : ℝ → ℂ) (C D : ℝ) (hc : Continuous c) (hd : Continuous d)
    (nc : ∀ θ, ‖c θ‖ = C) (nd : ∀ θ, ‖d θ‖ = D) (lt : D < 1) :
    HasSum (fun k : ℕ => ∫ θ in A, c θ * d θ ^ k) (∫ θ in A, c θ * (1 - d θ)⁻¹) := by
  have e (θ : ℝ) : c θ * (1 - d θ)⁻¹ = ∑' k : ℕ, c θ * d θ ^ k :=
    ((hasSum_geometric_of_norm_lt_one (show ‖d θ‖ < 1 by rw [nd]; exact lt)).mul_left _).tsum_eq.symm
  simp_rw [e]
  refine hasSum_integral_of_summable_integral_norm
    (F := fun k θ => c θ * d θ ^ k) (fun k =>
      (hc.mul (hd.pow k)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self) ?_
  have h0 := norm_nonneg (d 0)
  rw [nd] at h0
  simp only [norm_mul, norm_pow, nc, nd, setIntegral_const, smul_eq_mul]
  exact ((summable_geometric_of_lt_one h0 lt).mul_left C).mul_left _

lemma inside {r : ℝ} (hr : 0 < r) (hz : r < ‖z‖) :
    (∫ θ in A, (z - r * E θ)⁻¹) = 2 * π / z := by
  have nz : z ≠ 0 := norm_pos_iff.mp (hr.trans hz)
  have S := sumMode (fun _ => z⁻¹) (fun θ => ((r : ℂ) / z) * E θ) ‖z⁻¹‖ (r / ‖z‖)
    continuous_const (by unfold E; fun_prop) (fun _ => rfl)
    (fun θ => by simp [abs_of_pos hr]) (by rwa [div_lt_one (hr.trans hz)])
  have h (θ : ℝ) : z⁻¹ * (1 - r / z * E θ)⁻¹ = (z - r * E θ)⁻¹ := by
    rw [← mul_inv]; congr 1; field_simp
  simp_rw [h] at S
  refine S.unique ?_
  convert hasSum_ite_eq (0 : ℕ) (2 * π / z) using 1
  funext k
  by_cases hk : k = 0
  · simp only [hk, pow_zero, mul_one, setIntegral_const, Real.volume_real_Ioo, real_smul,
      max_eq_left (show 0 ≤ π - -π by linarith [Real.pi_pos]), ite_true, ofReal_sub, ofReal_neg]
    ring
  · simp only [ite_eq_right hk, mul_pow, integral_const_mul, mode hk, mul_zero]

lemma outsideCircle {r : ℝ} (hz : ‖z‖ < r) :
    (∫ θ in A, (z - r * E θ)⁻¹) = 0 := by
  have hr := (norm_nonneg _).trans_lt hz
  have nr : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have ci : Continuous (fun θ => (E θ)⁻¹) :=
    (show Continuous E by unfold E; fun_prop).inv₀ (fun θ => exp_ne_zero _)
  have S := sumMode (fun θ => -(r : ℂ)⁻¹ * (E θ)⁻¹)
    (fun θ => z / r * (E θ)⁻¹) r⁻¹ (‖z‖ / r)
    (continuous_const.mul ci) (continuous_const.mul ci)
    (fun θ => by simp [abs_of_pos hr]) (fun θ => by simp [abs_of_pos hr])
    (by rwa [div_lt_one hr])
  have h (θ : ℝ) : -(r : ℂ)⁻¹ * (E θ)⁻¹ * (1 - z / r * (E θ)⁻¹)⁻¹ =
      (z - r * E θ)⁻¹ := by
    have ne : E θ ≠ 0 := exp_ne_zero _
    rw [← inv_neg, ← mul_inv, ← mul_inv]; congr 1; field_simp
    ring
  simp_rw [h] at S
  refine S.unique ?_
  convert hasSum_zero (β := ℕ) (α := ℂ) using 1
  funext k
  have e (θ : ℝ) : -(r : ℂ)⁻¹ * (E θ)⁻¹ * (z / r * (E θ)⁻¹) ^ k =
      (-(r : ℂ)⁻¹ * (z / r) ^ k) * conj (E θ ^ (k+1)) := by
    have he : conj (E θ) = (E θ)⁻¹ := by simp [E, ← exp_conj, ← exp_neg]
    rw [map_pow, he, mul_pow, pow_succ]
    ring
  simp only [e, integral_const_mul, integral_conj, mode (Nat.succ_ne_zero k), map_zero, mul_zero]
end
end Arche.Lessons.Astra.GeoCurvesCurves1.Angular

