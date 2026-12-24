import Mathlib
noncomputable section
open Polynomial MeasureTheory Filter Topology
namespace Arche.Lessons.Orthogonal.FalseDeterminate

open Real
def w (a x : ℝ) := exp (-(log x)^2/2) / (√(2*π)*x) * (1+a*sin (2*π*log x))
def ρ (a : ℝ) := (volume.restrict (Set.Ioi (0:ℝ))).withDensity
  (fun x => ENNReal.ofReal (w a x))
lemma meas (a : ℝ) : Measurable (fun x => ENNReal.ofReal (w a x)) := by
  unfold w; fun_prop
lemma nn {a : ℝ} (ha : a = 0 ∨ a = 1) {x : ℝ} (hx : 0 < x) : 0 ≤ w a x := by
  unfold w
  apply mul_nonneg (by positivity)
  rcases ha with rfl|rfl
  · simp
  rw [one_mul]; linarith [neg_one_le_sin (2*π*log x)]
def g (x : ℝ) := exp (-(1/2:ℝ)*x^2)
lemma oddZero : (∫ x, g x * sin (2*π*x)) = 0 := by
  have H := integral_neg_eq_self (fun x : ℝ => g x * sin (2*π*x)) (μ := volume)
  simp only [g, neg_sq, mul_neg, sin_neg, integral_neg] at H
  unfold g
  linarith
lemma gaussian (a : ℝ) : (∫ x, g x * (1+a*sin (2*π*x))) = √(2*π) := by
  have hg : Integrable g := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)
  have hi : Integrable (fun x => g x * sin (2*π*x)) := by
    apply hg.mono' (by unfold g; fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < g x from exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _)
  simp_rw [mul_add, mul_one, mul_left_comm (g _) a]
  rw [integral_add hg (hi.const_mul a), integral_const_mul, oddZero, mul_zero, add_zero]
  unfold g
  rw [integral_gaussian, show π / (1/2) = 2*π by ring]
lemma shift (k : ℕ) (a u : ℝ) :
    exp (u+k) * (w a (exp (u+k)) * exp (u+k)^k) =
    exp ((k:ℝ)^2/2) / √(2*π) * (g u * (1+a*sin (2*π*u))) := by
  unfold w g
  rw [log_exp, show 2*π*(u+k) = 2*π*u + k*(2*π) by ring, sin_add_nat_mul_two_pi,
    ← exp_natCast_mul]
  have E : exp (-((u+k)^2)/2) * exp (k*(u+k)) =
      exp ((k:ℝ)^2/2) * exp (-(1/2:ℝ)*u^2) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  field_simp
  ring_nf at E ⊢
  linear_combination (1+a*sin (u*π*2)) * E
/-- ana.orthogonal.false-determinate.witness, shifted lognormal moments. -/
theorem moment {a : ℝ} (ha : a = 0 ∨ a = 1) (k : ℕ) :
    (∫ x, x^k ∂ρ a) = exp ((k:ℝ)^2/2) := by
  unfold ρ
  rw [integral_withDensity_eq_integral_toReal_smul (meas a)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have H : (∫ x in Set.Ioi (0:ℝ), (ENNReal.ofReal (w a x)).toReal • x^k) =
      ∫ x in Set.Ioi (0:ℝ), w a x * x^k := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [ENNReal.toReal_ofReal (nn ha hx), smul_eq_mul]
  rw [H, ← integral_comp_exp, ← integral_add_right_eq_self _ (k:ℝ)]
  simp only [smul_eq_mul, shift]
  rw [integral_const_mul, gaussian, div_mul_cancel₀ _ (by positivity)]

lemma cont (a : ℝ) : ContinuousOn (w a) (Set.Ioi 0) := by
  intro x hx
  have hx' : 0 < x := hx
  apply ContinuousAt.continuousWithinAt
  unfold w
  fun_prop (disch := positivity)
lemma different : ρ 0 ≠ ρ 1 := by
  intro e
  have h := (withDensity_eq_iff_of_sigmaFinite (meas 0).aemeasurable
    (meas 1).aemeasurable).mp e
  have H : w 0 =ᵐ[volume.restrict (Set.Ioi 0)] w 1 := by
    filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with x hx hx'
    simpa [ENNReal.toReal_ofReal (nn (Or.inl rfl) hx'),
      ENNReal.toReal_ofReal (nn (Or.inr rfl) hx')] using congrArg ENNReal.toReal hx
  have E := Measure.eqOn_of_ae_eq H (cont 0) (cont 1)
    (by rw [isOpen_Ioi.interior_eq]; exact subset_closure) (show exp (1/4) ∈ Set.Ioi (0:ℝ) from exp_pos _)
  simp only [w, log_exp, show 2*π*(1/4) = π/2 by ring, sin_pi_div_two,
    add_zero, mul_one] at E
  have hp : 0 < exp (-(1/4:ℝ)^2/2) / (√(2*π)*exp (1/4)) := by positivity
  linarith
lemma prob {a : ℝ} (ha : a = 0 ∨ a = 1) : IsProbabilityMeasure (ρ a) := by
  have h := moment ha 0
  simp [integral_const, Measure.real] at h
  have ne : ρ a Set.univ ≠ ⊤ := by intro e; simp [e] at h
  exact ⟨by simpa [ENNReal.ofReal_toReal ne] using congrArg ENNReal.ofReal h⟩
/-- ana.orthogonal.false-determinate.witness, distinct probability measures. -/
theorem witness : ρ 0 ≠ ρ 1 ∧ IsProbabilityMeasure (ρ 0) ∧ IsProbabilityMeasure (ρ 1) ∧
    ∀ k : ℕ, Integrable (fun x => x^k) (ρ 0) ∧ Integrable (fun x => x^k) (ρ 1) ∧
      (∫ x, x^k ∂ρ 0) = ∫ x, x^k ∂ρ 1 := by
  refine ⟨different, prob (.inl rfl), prob (.inr rfl), fun k => ?_⟩
  have A := moment (Or.inl rfl) k
  have B := moment (Or.inr rfl) k
  refine ⟨?_, ?_, A.trans B.symm⟩
  · by_contra h; rw [integral_undef h] at A; exact (exp_pos _).ne A
  · by_contra h; rw [integral_undef h] at B; exact (exp_pos _).ne B
